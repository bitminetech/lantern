import LanternReference.GetMaxPayloadGasLimit
import LanternReference.UpgradeDepositCount
import LanternModels.ARM64.lantern_upgrade_deposit_countImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.UpgradeDepositCount

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeDepositCount
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 17*a.count+11

abbrev words := lantern_upgrade_deposit_count.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish : Instr := .str .X64 (r 11) (.Offset (r 3) 0)

private def prefixByte : Instr := .ldr .W32 .B8 false (r 10) (.Offset (r 0) 48)
private def testPrefix : Instr := .addSubImm .W64 .SUBS .xzr (r 10) 2 false

def instrs : Array Instr :=
  #[movZ 9 0, movZ 11 0, movZ 12 0x4000, .moveWide .W64 .MOVK (r 12) 0x7359 16,
    .moveWide .W64 .MOVK (r 12) 7 32,
    field 10 1 8, regOp .SUBS .xzr (r 9) (r 10), .bCond .CS 60,
    field 10 0 104, immOp .ADD 10 10 1, .cbz .W64 false (r 10) 28,
    prefixByte, testPrefix, .bCond .NE 20, field 10 2 0,
    regOp .SUBS .xzr (r 12) (r 10), .bCond .CS 8, immOp .ADD 11 11 1,
    immOp .ADD 0 0 128, immOp .ADD 2 2 8, immOp .ADD 9 9 1, .b (-64),
    publish, movZ 0 0, retInst]

theorem decoded (i : Fin 25) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 100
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 25} (pc : s.pc = pcAt e i.val) :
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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 3) (get s 11))).advancePC := by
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
  have hsize : e.prog.code.length = 100 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 100 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 25}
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
  [⟨pcAt e 22,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 23, quiet e 24]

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
    p.evalInst (immOp .ADD 9 9 1) s = (put s 9 (get s 9 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 22 b)
    (n : Nat) (bound : n < 2^64) (index : get b 11 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 23 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 24 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨24,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 24 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 22,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨22,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 3)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 23) :=
    one (s := c) (i := ⟨23,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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
    (dst base off p : Nat) (small : dst = 10 ∨ dst = 11)
    (hi : i < 25) (op : instrs[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b ∧
      get b dst = addr (u64At m p) ∧ get b 9 = get s 9 ∧ get b 0 = get s 0 := by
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


def readByte (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,1⟩],none⟩

private theorem prefixStep (p : Program) (s : State)
    (hc : s.mem.canRead (get s 0 + 48) 1 = true) :
    p.evalInst prefixByte s =
      (put s 10 ((s.mem.read8 (get s 0 + 48)).setWidth 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + 48#64) 1 = true at hc
  simp [Program.evalInst, prefixByte, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  have trim (x : BitVec 8) : ((x.setWidth 64).setWidth 32).setWidth 64 = x.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  change (put s 10 (((_ : BitVec 8).setWidth 64).setWidth 32 |>.setWidth 64)).advancePC = _
  rw [trim]
  <;> rfl

private theorem prefixCompare (p : Program) (s : State) :
    p.evalInst testPrefix s =
      (s.setPState (AddWithCarry64 (get s 10) (~~~(2#64)) true).2).advancePC := by
  rfl

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 5 (a.query+8) :: quiet e 6 :: quiet e 7 :: finishLog e a
  | i, n+1 =>
    readLog e 5 (a.query+8) :: quiet e 6 :: quiet e 7 :: readLog e 8 (activation a i) :: quiet e 9 :: quiet e 10 ::
      (if waiting m a i then quiet e 17 :: quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n else readByte e 11 (credential a i) :: quiet e 12 :: quiet e 13 ::
      (if compounding m a i then readLog e 14 (balance a i) :: quiet e 15 :: quiet e 16 ::
      ((if excess m a i then [quiet e 17] else []) ++ quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n) else quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n))

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) (ha : admitted e m a) (i n counted : Nat)
    (next : ∀ t, Ready e a 5 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) → get t 2 = addr (balance a (i+1)) → get t 12 = 32000000000 → get t 11 = addr counted →
      Runs e m a t (counted + search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 18 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) (bal : get s 2 = addr (balance a i)) (minBal : get s 12 = 32000000000) (acc : get s 11 = addr counted) :
    Runs e m a s (counted + search m a (i+1) n)
      (quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n) := by
  let c := (put s 0 (addr (atIndex a (i+1)))).advancePC
  let q := (put c 2 (addr (balance a (i+1)))).advancePC
  let d := (put q 9 (addr (i+1))).advancePC
  let t := d.setPC (d.pc + (-64))
  have add : e.prog.evalInst (immOp .ADD 0 0 128) s = c := by
    have eq : e.prog.evalInst (immOp .ADD 0 0 128) s =
        (put s 0 (get s 0 + 128)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
        State.readReg, addWithCarry64_false_res]
    rw [eq,row,show (128 : BitVec 64) = addr a.stride from rfl,← BitVec.ofNat_add,nextIndex]
  have shift : e.prog.evalInst (immOp .ADD 2 2 8) c = q := by
    have eq : e.prog.evalInst (immOp .ADD 2 2 8) c =
        (put c 2 (get c 2 + 8)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
        State.readReg,addWithCarry64_false_res]
    have x : get c 2 = addr (balance a i) := by
      simp (config := {decide := true}) only [c,getNext,getPutOther,bal]
    rw [eq,x,show (8 : BitVec 64) = addr 8 from rfl,← BitVec.ofNat_add,nextBalance]
  have inc : e.prog.evalInst (immOp .ADD 9 9 1) q = d := by
    have x : get q 9 = addr i := by
      simp (config := {decide := true}) only [q,c,getNext,getPutOther,ix]
    rw [bump,x,show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]
  have pc : c.pc = pcAt e 19 := advancePcAt (s := put s 0 _) h.pc
  have pq : q.pc = pcAt e 20 := advancePcAt (s := put c 2 _) pc
  have pd : d.pc = pcAt e 21 := advancePcAt (s := put q 9 _) pq
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have second : Fragment e s c (quiet e 18) :=
    one (s := s) (i := ⟨18,by decide⟩) ha.1 loaded h.running h.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have shifted : Fragment e c q (quiet e 19) :=
    one (s := c) (i := ⟨19,by decide⟩) ha.1 loaded h.running pc rfl rfl shift
      (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  have third : Fragment e q d (quiet e 20) :=
    one (s := q) (i := ⟨20,by decide⟩) ha.1 loaded h.running pq rfl rfl inc
      (Event.mk.injEq .. |>.mpr ⟨pq,h.sp,rfl,rfl⟩)
  have fourth : Fragment e d t (quiet e 21) :=
    one (s := d) (t := t) (i := ⟨21,by decide⟩) ha.1 loaded h.running pd rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩)
  have T : Ready e a 5 t := by
    refine ⟨pcForward pd (-64) (by decide),h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [t,d,q,c,getPc,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [t,d,q,c,getPc,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [t,d,q,c,getPc,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 2 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        h.saved j lo up]
  obtain ⟨f,walk,post⟩ := next t T
    (by simp (config := {decide := true}) only [t,d,getPc,getNext,getPutSame])
    (by simp (config := {decide := true}) only [t,d,q,c,getPc,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [t,d,q,getPc,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [t,d,q,c,getPc,getNext,getPutOther,minBal])
    (by simp (config := {decide := true}) only [t,d,q,c,getPc,getNext,getPutOther,acc])
  exact ⟨f,second _ _ (shifted _ _ (third _ _ (fourth _ _ walk))),post⟩


private theorem prefixEq (x : BitVec 8) : x.setWidth 64 = 2#64 ↔ x = 2#8 := by
  rw [← BitVec.toNat_inj,← BitVec.toNat_inj (x := x),BitVec.toNat_setWidth,show (2#64).toNat = 2 by decide,show (2#8).toNat = 2 by decide]
  omega

private theorem prefixSub (x : BitVec 64) : x - 2#64 = 0#64 ↔ x = 2#64 := by
  bv_omega

private theorem increment {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n counted : Nat) (le : counted ≤ i) (_lt : i < a.count)
    (next : ∀ v, v ≤ i+1 → ∀ t, Ready e a 5 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      get t 2 = addr (balance a (i+1)) → get t 12 = 32000000000 → get t 11 = addr v → Runs e m a t (v + search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 17 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i))
    (bal : get s 2 = addr (balance a i)) (minBal : get s 12 = 32000000000) (acc : get s 11 = addr counted) :
    Runs e m a s ((counted+1) + search m a (i+1) n)
      (quiet e 17 :: quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n) := by
  let d := (put s 11 (addr (counted+1))).advancePC
  have add : e.prog.evalInst (immOp .ADD 11 11 1) s = d := by
    have eq : e.prog.evalInst (immOp .ADD 11 11 1) s =
        (put s 11 (get s 11 + 1)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
        addWithCarry64_false_res]
    rw [eq,acc,show addr counted + 1 = addr (counted+1) from (BitVec.ofNat_add ..).symm]
  have first : Fragment e s d (quiet e 17) :=
    one (s := s) (i := ⟨17,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have D : Ready e a 18 d := by
    refine ⟨advancePcAt (s := put s 11 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [d,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [d,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := advance he ha i n (counted+1) (next _ (by omega)) d D
    (by simp (config := {decide := true}) only [d,getNext,getPutOther,ix])
    (by simp (config := {decide := true}) only [d,getNext,getPutOther,row])
    (by simp (config := {decide := true}) only [d,getNext,getPutOther,bal])
    (by simp (config := {decide := true}) only [d,getNext,getPutOther,minBal])
    (by simp (config := {decide := true}) only [d,getNext,getPutSame])
  exact ⟨f,first _ _ walk,post⟩

private theorem excessCase {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n counted : Nat) (le : counted ≤ i) (lt : i < a.count)
    (next : ∀ v, v ≤ i+1 → ∀ t, Ready e a 5 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      get t 2 = addr (balance a (i+1)) → get t 12 = 32000000000 → get t 11 = addr v → Runs e m a t (v + search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 14 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i))
    (bal : get s 2 = addr (balance a i)) (minBal : get s 12 = 32000000000) (acc : get s 11 = addr counted) :
    Runs e m a s ((if excess m a i then counted+1 else counted) + search m a (i+1) n)
      (readLog e 14 (balance a i) :: quiet e 15 :: quiet e 16 ::
      ((if excess m a i then [quiet e 17] else []) ++ quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (balance a i))
  let b := (put s 10 x).advancePC
  have loc : get s 2 + addr 0 = addr (balance a i) := by rw [bal,← BitVec.ofNat_add,Nat.add_zero]
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 2 0 (balance a i) (by decide) (by decide) rfl loc
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.balancesFit (by omega : i*8+8 ≤ a.count*8) hj)))
  let u := (b.setPState (AddWithCarry64 32000000000 (~~~x) true).2).advancePC
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 12) (r 10)) b = u := by
    rw [cmpStep]
    simp (config := {decide := true}) only [u,b,getNext,getPutOther,getPutSame,minBal]
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have cmpLog : Fragment e b u (quiet e 15) :=
    one (s := b) (i := ⟨15,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have pu : u.pc = pcAt e 16 := advancePcAt (s := b.setPState _) B.pc
  have second : Fragment e u (e.prog.evalInst (.bCond .CS 8) u) (quiet e 16) :=
    one (s := u) (i := ⟨16,by decide⟩) ha.1 loaded h.running pu rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pu,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .CS 8) u =
      if excess m a i then u.advancePC else u.setPC (u.pc+8) := by
    change (if (AddWithCarry64 32000000000 (~~~x) true).2.c then u.setPC (u.pc+8) else u.advancePC) = _
    rw [subC]
    simp only [decide_eq_true_eq,x,UpgradeDepositCount.word,← Nat.not_lt,ite_not,excess]
    rfl
  have balB : get b 2 = addr (balance a i) := by
    simp (config := {decide := true}) only [b,getNext,getPutOther,bal]
  have limitB : get b 12 = 32000000000 := by
    simp (config := {decide := true}) only [b,getNext,getPutOther,minBal]
  have accB : get b 11 = addr counted := by
    simp (config := {decide := true}) only [b,getNext,getPutOther,acc]
  rw [branch] at second
  by_cases take : excess m a i
  · rw [ite_eq_left take] at second
    simp only [ite_eq_left take,List.cons_append,List.nil_append]
    have T : Ready e a 17 u.advancePC :=
      ⟨advancePcAt pu,h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
    obtain ⟨f,walk,post⟩ := increment he ha i n counted le lt next _ T
      (ixB.trans ix) (rowB.trans row) balB limitB accB
    exact ⟨f,first _ _ (cmpLog _ _ (second _ _ walk)),post⟩
  · rw [ite_eq_right take] at second
    simp only [ite_eq_right take,List.cons_append,List.nil_append]
    have T : Ready e a 18 (u.setPC (u.pc+8)) :=
      ⟨pcForward pu 8 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
    obtain ⟨f,walk,post⟩ := advance he ha i n counted (next _ (by omega)) _ T
      (ixB.trans ix) (rowB.trans row) balB limitB accB
    exact ⟨f,first _ _ (cmpLog _ _ (second _ _ walk)),post⟩

private theorem prefixCase {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n counted : Nat) (le : counted ≤ i) (lt : i < a.count)
    (next : ∀ v, v ≤ i+1 → ∀ t, Ready e a 5 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      get t 2 = addr (balance a (i+1)) → get t 12 = 32000000000 → get t 11 = addr v → Runs e m a t (v + search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 11 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i))
    (bal : get s 2 = addr (balance a i)) (minBal : get s 12 = 32000000000) (acc : get s 11 = addr counted) :
    Runs e m a s ((if compounding m a i ∧ excess m a i then counted+1 else counted) + search m a (i+1) n)
      (readByte e 11 (credential a i) :: quiet e 12 :: quiet e 13 ::
      (if compounding m a i then readLog e 14 (balance a i) :: quiet e 15 :: quiet e 16 ::
      ((if excess m a i then [quiet e 17] else []) ++ quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n) else quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n)) := by
  let x := m (addr (credential a i))
  let b := (put s 10 (x.setWidth 64)).advancePC
  have loc : get s 0 + 48 = addr (credential a i) := by
    rw [row];exact (BitVec.ofNat_add ..).symm
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have perm : s.mem.canRead (get s 0 + 48) 1 = true := by
    rw [loc,h.mem]
    apply ha.2.readPerm
    have fit := he.tableFit
    have := fitAt he lt
    unfold Fits at fit
    apply Or.inl
    unfold Within credential atIndex
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have first : Fragment e s b (readByte e 11 (credential a i)) := by
    apply one (s := s) (i := ⟨11,by decide⟩) ha.1 loaded h.running h.pc rfl rfl
    · change e.prog.evalInst prefixByte s = _
      rw [prefixStep _ _ perm,loc,h.mem,ha.2.memory]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc,rfl⟩
  have B : Ready e a 12 b := by
    refine ⟨advancePcAt (s := put s 10 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),h.saved j lo up]
  let f := (AddWithCarry64 (x.setWidth 64) (~~~(2#64)) true).2
  let u := (b.setPState f).advancePC
  have cmp : e.prog.evalInst testPrefix b = u := by
    rw [prefixCompare,show get b 10 = x.setWidth 64 from getPutSame s 10 _ (by decide)]
  have cmpLog : Fragment e b u (quiet e 12) :=
    one (s := b) (i := ⟨12,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have pu : u.pc = pcAt e 13 := advancePcAt (s := b.setPState f) B.pc
  have second : Fragment e u (e.prog.evalInst (.bCond .NE 20) u) (quiet e 13) :=
    one (s := u) (i := ⟨13,by decide⟩) ha.1 loaded h.running pu rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pu,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .NE 20) u =
      if compounding m a i then u.advancePC else u.setPC (u.pc+20) := by
    change (if !f.z then u.setPC (u.pc+20) else u.advancePC) = _
    have eq : x.setWidth 64 = 2#64 ↔ compounding m a i := by
      change x.setWidth 64 = 2#64 ↔ x = 2#8
      exact prefixEq x
    unfold f
    rw [subZ]
    simp [prefixSub,eq]
  have ixB : get b 9 = get s 9 := by simp (config := {decide := true}) only [b,getNext,getPutOther]
  have rowB : get b 0 = get s 0 := by simp (config := {decide := true}) only [b,getNext,getPutOther]
  have balB : get b 2 = addr (balance a i) := by
    simp (config := {decide := true}) only [b,getNext,getPutOther,bal]
  have limitB : get b 12 = 32000000000 := by
    simp (config := {decide := true}) only [b,getNext,getPutOther,minBal]
  have accB : get b 11 = addr counted := by
    simp (config := {decide := true}) only [b,getNext,getPutOther,acc]
  rw [branch] at second
  by_cases take : compounding m a i
  · rw [ite_eq_left take] at second
    simp only [ite_eq_left take,List.cons_append,List.nil_append]
    have T : Ready e a 14 u.advancePC :=
      ⟨advancePcAt pu,h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
    obtain ⟨f,walk,post⟩ := excessCase he ha i n counted le lt next _ T
      (ixB.trans ix) (rowB.trans row) balB limitB accB
    simp [hit,take] at post ⊢
    exact ⟨f,first _ _ (cmpLog _ _ (second _ _ walk)),post⟩
  · rw [ite_eq_right take] at second
    simp only [ite_eq_right take,List.cons_append,List.nil_append]
    have T : Ready e a 18 (u.setPC (u.pc+20)) :=
      ⟨pcForward pu 20 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
    obtain ⟨f,walk,post⟩ := advance he ha i n counted (next _ (by omega)) _ T
      (ixB.trans ix) (rowB.trans row) balB limitB accB
    simp [hit,take] at post ⊢
    exact ⟨f,first _ _ (cmpLog _ _ (second _ _ walk)),post⟩

private theorem inspectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n counted : Nat) (le : counted ≤ i) (lt : i < a.count)
    (next : ∀ v, v ≤ i+1 → ∀ t, Ready e a 5 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      get t 2 = addr (balance a (i+1)) → get t 12 = 32000000000 → get t 11 = addr v → Runs e m a t (v + search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 8 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i))
    (bal : get s 2 = addr (balance a i)) (minBal : get s 12 = 32000000000) (acc : get s 11 = addr counted) :
    Runs e m a s (counted + search m a i (n+1))
      (readLog e 8 (activation a i) :: quiet e 9 :: quiet e 10 ::
      (if waiting m a i then quiet e 17 :: quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n else readByte e 11 (credential a i) :: quiet e 12 :: quiet e 13 ::
      (if compounding m a i then readLog e 14 (balance a i) :: quiet e 15 :: quiet e 16 ::
      ((if excess m a i then [quiet e 17] else []) ++ quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n) else quiet e 18 :: quiet e 19 :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n))) := by
  let x := addr (u64At m (activation a i))
  let b := (put s 10 x).advancePC
  have loc : get s 0 + addr 104 = addr (activation a i) := by rw [row,← BitVec.ofNat_add]; rfl
  obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 0 104 (activation a i) (by decide) (by decide) rfl loc
    (by
      intro j hj
      apply Or.inl
      unfold activation atIndex
      rw [Nat.add_assoc]
      exact addr_within_sub he.tableFit (fitEpoch he lt) hj)
  let u := (put b 10 (x+1)).advancePC
  have inc : e.prog.evalInst (immOp .ADD 10 10 1) b = u := by
    have eq : e.prog.evalInst (immOp .ADD 10 10 1) b =
        (put b 10 (get b 10 + 1)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
        addWithCarry64_false_res]
    rw [eq,show get b 10 = x from v]
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have incLog : Fragment e b u (quiet e 9) :=
    one (s := b) (i := ⟨9,by decide⟩) ha.1 loaded h.running B.pc rfl rfl inc
      (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
  have pu : u.pc = pcAt e 10 := advancePcAt (s := put b 10 _) B.pc
  have second : Fragment e u (e.prog.evalInst (.cbz .W64 false (r 10) 28) u) (quiet e 10) :=
    one (s := u) (i := ⟨10,by decide⟩) ha.1 loaded h.running pu rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pu,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.cbz .W64 false (r 10) 28) u =
      if waiting m a i then u.setPC (u.pc+28) else u.advancePC := by
    have z : get u 10 = 0 ↔ waiting m a i := by
      rw [show get u 10 = x+1 from getPutSame b 10 _ (by decide)]
      have hx : x.toNat = u64At m (activation a i) := UpgradeDepositCount.word _ _
      unfold waiting
      rw [← hx]
      bv_omega
    simp only [Program.evalInst,execInstWithSvc,State.readReg]
    change (if (get u 10 == 0) = true then u.setPC (u.pc+28) else u.advancePC) = _
    simp only [beq_iff_eq,z]
  have ur : get u 1 = addr a.query := by
    simp (config := {decide := true}) only [u,getNext,getPutOther]; exact B.right
  have uo : get u 3 = addr a.out := by
    simp (config := {decide := true}) only [u,getNext,getPutOther]; exact B.out
  have us (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get u j = get e.state j := by
    simp only [u,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]; exact B.saved j lo up
  have ixU : get u 9 = addr i := by
    simp (config := {decide := true}) only [u,b,getNext,getPutOther,ix]
  have rowU : get u 0 = addr (atIndex a i) := by
    simp (config := {decide := true}) only [u,b,getNext,getPutOther,row]
  have balU : get u 2 = addr (balance a i) := by
    simp (config := {decide := true}) only [u,b,getNext,getPutOther,bal]
  have limitU : get u 12 = 32000000000 := by
    simp (config := {decide := true}) only [u,b,getNext,getPutOther,minBal]
  have accU : get u 11 = addr counted := by
    simp (config := {decide := true}) only [u,b,getNext,getPutOther,acc]
  rw [branch] at second
  rw [more]
  by_cases take : waiting m a i
  · rw [ite_eq_left take] at second
    simp only [ite_eq_left take,List.cons_append,List.nil_append]
    have T : Ready e a 17 (u.setPC (u.pc+28)) :=
      ⟨pcForward pu 28 (by decide),h.running,h.mem,h.sp,h.fp,ur,uo,us⟩
    obtain ⟨f,walk,post⟩ := increment he ha i n counted le lt next _ T
      ixU rowU balU limitU accU
    simp [hit,take] at post ⊢
    exact ⟨f,first _ _ (incLog _ _ (second _ _ walk)),post⟩
  · rw [ite_eq_right take] at second
    simp only [ite_eq_right take,List.cons_append,List.nil_append]
    have T : Ready e a 11 u.advancePC :=
      ⟨advancePcAt pu,h.running,h.mem,h.sp,h.fp,ur,uo,us⟩
    obtain ⟨f,walk,post⟩ := prefixCase he ha i n counted le lt next _ T
      ixU rowU balU limitU accU
    simp [hit,take] at post ⊢
    exact ⟨f,first _ _ (incLog _ _ (second _ _ walk)),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count)
    (counted : Nat) (le : counted ≤ i) (s : State) (h : Ready e a 5 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) (bal : get s 2 = addr (balance a i)) (minBal : get s 12 = 32000000000) (acc : get s 11 = addr counted) :
    Runs e m a s (counted + search m a i n) (scan e m a i n) := by
  induction n generalizing i counted s with
  | _ =>
    let x := addr i
    let y := addr (u64At m (a.query+8))
    let b := (put s 10 y).advancePC
    let t := (b.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
    obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 1 8 (a.query+8) (by decide) (by decide) rfl
      (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 8+8 ≤ 16) hj)))
    have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) b = t := by
      rw [cmpStep]
      simp (config := {decide := true}) only [t,b,getNext,getPutOther,getPutSame,ix,x]
    have pt : t.pc = pcAt e 7 := advancePcAt (s := b.setPState _) B.pc
    have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
    have second : Fragment e b t (quiet e 6) :=
      one (s := b) (i := ⟨6,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
        (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
    have third : Fragment e t (e.prog.evalInst (.bCond .CS 60) t) (quiet e 7) :=
      one (s := t) (i := ⟨7,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
    have branch : e.prog.evalInst (.bCond .CS 60) t =
        if i < a.count then t.advancePC else t.setPC (t.pc+60) := by
      change (if (AddWithCarry64 x (~~~y) true).2.c then t.setPC (t.pc+60) else t.advancePC) = _
      have bound := countBound he
      have xx : x.toNat = i := Nat.mod_eq_of_lt (by omega)
      have yy : y.toNat = a.count := (UpgradeDepositCount.word _ _).trans he.countEq
      rw [subC]
      simp only [decide_eq_true_eq,xx,yy,← Nat.not_lt,ite_not]
    rw [branch] at third
    have accB : get b 11 = addr counted := by
      simp (config := {decide := true}) only [b,getNext,getPutOther,acc]
    rw [scan]
    first
    | (have no : ¬i < a.count := by omega
       rw [ite_eq_right no] at third
       have T : Ready e a 22 (t.setPC (t.pc+60)) :=
         ⟨pcForward pt 60 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
       rw [empty,Nat.add_zero]
       obtain ⟨f,walk,post⟩ := finish he ha _ T counted (by have := countBound he;omega) accB
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)
    | (rename_i k ih
       have lt : i < a.count := by omega
       rw [ite_eq_left lt] at third
       have T : Ready e a 8 t.advancePC :=
         ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,B.right,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := inspectRow he ha i k counted le lt (ih (i+1) (by omega)) _ T
         (ixB.trans ix) (rowB.trans row)
         (by change get b 2 = _;simp (config := {decide := true}) only [b,getNext,getPutOther,bal])
         (by change get b 12 = _;simp (config := {decide := true}) only [b,getNext,getPutOther,minBal]) accB
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: quiet e 1 :: quiet e 2 :: quiet e 3 :: quiet e 4 :: scan e m a 0 a.count


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s := (put e.state 9 0).advancePC
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have first : Fragment e e.state s (quiet e 0) :=
    one (s := e.state) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      (movZStep e.prog e.state 9 0) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  have ready : Ready e a 1 s := by
    refine ⟨advancePcAt (s := put e.state 9 0) pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (1#5) ≠ 9#5)]
      exact ha.2.argRegs 1 (by simp [argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (3#5) ≠ 9#5)]
      exact ha.2.argRegs 3 (by simp [argsList])
    · intro j lo up
      simp only [s,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18))]
  let b := (put s 11 0).advancePC
  have second : Fragment e s b (quiet e 1) :=
    one (s := s) (i := ⟨1,by decide⟩) ha.1 ha.2.loaded ha.2.running ready.pc rfl rfl
      (movZStep e.prog s 11 0) (Event.mk.injEq .. |>.mpr ⟨ready.pc,rfl,rfl,rfl⟩)
  let c := (put b 12 0x4000).advancePC
  let d := (put c 12 0x73594000).advancePC
  let q := (put d 12 32000000000).advancePC
  have pb : b.pc = pcAt e 2 := advancePcAt (s := put s 11 _) ready.pc
  have pc' : c.pc = pcAt e 3 := advancePcAt (s := put b 12 _) pb
  have pd : d.pc = pcAt e 4 := advancePcAt (s := put c 12 _) pc'
  have third : Fragment e b c (quiet e 2) :=
    one (s := b) (i := ⟨2,by decide⟩) ha.1 ha.2.loaded ha.2.running pb rfl rfl
      (movZStep e.prog b 12 0x4000) (Event.mk.injEq .. |>.mpr ⟨pb,rfl,rfl,rfl⟩)
  have k1 : e.prog.evalInst (.moveWide .W64 .MOVK (r 12) 0x7359 16) c = d := by
    have eq : e.prog.evalInst (.moveWide .W64 .MOVK (r 12) 0x7359 16) c =
        (put c 12 ((get c 12 &&& ~~~(0xffff#64 <<< 16)) ||| (0x7359#64 <<< 16))).advancePC := by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.writeReg,State.readReg]
      rfl
    rw [eq,show get c 12 = 0x4000 from getPutSame b 12 _ (by decide)]
    rfl
  have k2 : e.prog.evalInst (.moveWide .W64 .MOVK (r 12) 7 32) d = q := by
    have eq : e.prog.evalInst (.moveWide .W64 .MOVK (r 12) 7 32) d =
        (put d 12 ((get d 12 &&& ~~~(0xffff#64 <<< 32)) ||| (7#64 <<< 32))).advancePC := by
      simp only [Program.evalInst,execInstWithSvc,execMoveWide,State.writeReg,State.readReg]
      rfl
    rw [eq,show get d 12 = 0x73594000 from getPutSame c 12 _ (by decide)]
    rfl
  have fourth : Fragment e c d (quiet e 3) :=
    one (s := c) (i := ⟨3,by decide⟩) ha.1 ha.2.loaded ha.2.running pc' rfl rfl
      k1 (Event.mk.injEq .. |>.mpr ⟨pc',rfl,rfl,rfl⟩)
  have fifth : Fragment e d q (quiet e 4) :=
    one (s := d) (i := ⟨4,by decide⟩) ha.1 ha.2.loaded ha.2.running pd rfl rfl
      k2 (Event.mk.injEq .. |>.mpr ⟨pd,rfl,rfl,rfl⟩)
  have Q : Ready e a 5 q := by
    refine ⟨advancePcAt (s := put d 12 _) pd,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp (config := {decide := true}) only [q,d,c,b,getNext,getPutOther,ready.right]
    · simp (config := {decide := true}) only [q,d,c,b,getNext,getPutOther,ready.out]
    · intro j lo up
      simp only [q,d,c,b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 12 < 18)),ready.saved j lo up]
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 (Nat.zero_add _) 0 (by decide) q Q
    (by simp (config := {decide := true}) only [q,d,c,b,s,getNext,getPutSame,getPutOther])
    (by simp (config := {decide := true}) only [q,d,c,b,s,getNext,getPutOther,atIndex,Nat.zero_mul,Nat.add_zero]
        exact ha.2.argRegs 0 (by simp [argsList]))
    (by simp (config := {decide := true}) only [q,d,c,b,s,getNext,getPutOther,balance,Nat.zero_mul,Nat.add_zero]
        exact ha.2.argRegs 2 (by simp [argsList]))
    (by simp (config := {decide := true}) only [q,getNext,getPutSame])
    (by simp (config := {decide := true}) only [q,d,c,b,getNext,getPutSame,getPutOther])
  rw [ref_eq,← Nat.zero_add (search m a 0 a.count)]
  exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ (fifth _ _ walk)))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d w, d+w ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),w⟩) ∨
      (∃ d, d+8 ≤ a.count*8 ∧ x = ⟨false,addr (a.balances+d),8⟩) ∨
      ∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d w, d+w ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),w⟩) ∨
      (∃ d, d+8 ≤ a.count*8 ∧ x = ⟨false,addr (a.balances+d),8⟩) ∨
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
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+1 ≤ a.count*a.stride) :
    Safe e a (readByte e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,1,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.epoch {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*a.stride) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,8,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.amount {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*8) :
    Safe e a (readLog e i (a.balances+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 24).skip 23
  exact tail.add 22 [⟨true,addr a.out,8⟩] (by simp)

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (d k : Nat) (fit : d+k ≤ a.count) :
    Safe e a (scan e m a d k) (17*k+6) := by

  induction k generalizing d with
  | zero =>
    rw [scan]
    exact (((safeFinish e a).skip 7).skip 6).query 5 8 (by decide)
  | succ k ih =>
    have tail := ih (d+1) (by omega)
    have shifted := (((tail.skip 21).skip 20).skip 19).skip 18
    have endRow {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      ((h.skip 16).skip 15).amount 14 (d*8) (by omega)
    have tag {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      ((h.skip 13).skip 12).row 11 (d*a.stride+48) (by have := fitAt he (by omega : d < a.count);omega)
    have extend {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      (((((h.skip 10).skip 9).epoch 8 (d*a.stride+104) (fitEpoch he (by omega : d < a.count))).skip 7).skip 6).query 5 8 (by decide)
    rw [scan]
    simp only [credential,activation,balance,atIndex,Nat.add_assoc a.table]
    split
    · have done := extend (shifted.skip 17)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
    split
    · split
      · simp only [List.cons_append,List.nil_append]
        have done := extend (tag (endRow (shifted.skip 17)))
        exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
      · simp only [List.nil_append]
        have done := extend (tag (endRow shifted))
        exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
    · have done := extend (tag shifted)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) :=
  (((((safe e m a he 0 a.count (by omega)).skip 4).skip 3).skip 2).skip 1).skip 0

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
  · exact Or.inr (Or.inr (addr_within_sub he.balancesFit hd (List.mem_range.mp hj)))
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

  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      scan e₁ m₁ a d k = scan e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [scan,readByte,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      obtain ⟨w,p,b,_⟩ := rowAgree he (fun q h => hm q h fun t => t) d (by omega)
      simp only [scan,readByte,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1,w,p,b,same]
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

abbrev ControlTrace := Lantern.Reference.UpgradeDepositCount.ControlTrace machine controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 100 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.balances)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 100
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 100 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 100),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 100 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 100 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 100))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 100 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 16) ∨ (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 0) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.UpgradeDepositCount
