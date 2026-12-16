import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.AttestationSameSlot
import LanternModels.ARM64.lantern_is_attestation_same_slotImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_is_attestation_same_slot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AttestationSameSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 60

def words (p : Preset) := match p with
  | .mainnet => lantern_is_attestation_same_slot.words0
  | .minimal => lantern_is_attestation_same_slot.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Nat) (off : BitVec 64) : Instr := .str .X64 (r src) (.Offset (r 2) off)

private abbrev windowMask (p : Preset) (j : Nat) : Instr :=
  .logicalImm .W64 .AND (r j) (r j) (addr (slotsPerHistoricalRoot p - 1))
private abbrev sh (j : Nat) : Instr := .bitfield .W64 .UBFM (r j) (r j) 59 58
private abbrev plus : Instr := regOp .ADDS (r 7) (r 5) (r 7)
private abbrev minusOne : Instr := .addSubImm .W64 .SUB (r 6) (r 5) 1 false
private abbrev both : Instr := .logicalShift .W64 .AND (r 4) (r 4) (r 10) .LSL 0
private abbrev setDifferent : Instr := .condSelect .W64 .CSINC (r 10) .xzr .xzr .EQ
private abbrev xorWord (j : Nat) : Instr := .logicalShift .W64 .EOR (r j) (r j) (r 9) .LSL 0
private abbrev mergeWord : Instr := .logicalShift .W64 .ORR (r 7) (r 7) (r 8) .LSL 0
private abbrev compareZero : Instr := .addSubImm .W64 .SUBS .xzr (r 7) 0 false
private abbrev setFlag : Instr := .condSelect .W64 .CSINC (r 4) .xzr .xzr .NE

def instrs (p : Preset) : Array Instr :=
  #[field 5 1 0,movZ 4 1,.cbz .W64 false (r 5) 204,
    field 6 0 48,regOp .SUBS .xzr (r 5) (r 6),.bCond .CS 204,
    movZ 7 (BitVec.ofNat 16 (slotsPerHistoricalRoot p)),plus,.bCond .CS 200,
    regOp .SUBS .xzr (r 7) (r 6),.bCond .LS 184,minusOne,
    windowMask p 5,windowMask p 6,sh 5,
    sh 6,regOp .ADD (r 5) (r 0) (r 5),regOp .ADD (r 6) (r 0) (r 6),
    field 7 5 184,field 9 1 16,xorWord 7,
    field 8 5 192,field 9 1 24,xorWord 8,
    mergeWord,field 8 5 200,field 9 1 32,
    xorWord 8,mergeWord,field 8 5 208,
    field 9 1 40,xorWord 8,mergeWord,
    compareZero,setFlag,field 7 6 184,
    field 9 1 16,xorWord 7,field 8 6 192,
    field 9 1 24,xorWord 8,mergeWord,
    field 8 6 200,field 9 1 32,xorWord 8,
    mergeWord,field 8 6 208,field 9 1 40,
    xorWord 8,mergeWord,compareZero,
    setDifferent,both,publish 4 0,
    movZ 0 0,retInst,movZ 0 2,
    retInst,movZ 0 4,retInst]

theorem decoded (p : Preset) (i : Fin 60) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 240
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 60} (pc : s.pc = pcAt e i.val) :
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

private theorem codeAfterStore {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 240 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 240 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 60}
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
  right : get s 0 = addr a.state
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩



def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine.returned e f ∧ f.status = .Running ∧
      (∀ x, f.mem.perm x = e.state.mem.perm x) ∧
      (∀ x, e.state.mem.isLazyFree x = false → f.mem.isLazyFree x = false)) ∧
    Post m a (get f 0).toNat f.mem.read8

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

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
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 2)
    (hi : i < 60) (op : (instrs a.preset)[i]! = field dst base (addr off))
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
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 2)
    (hi : i < 60) (op : Instr) (hw : (instrs a.preset)[i]! = op)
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
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 2#5 ≠ BitVec.ofNat 5 dst by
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


private theorem storeStep (p : Program) (s : State) (src : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s 2 + off) 8 = true) :
    p.evalInst (publish src off) s =
      (s.setMem (s.mem.write64 (get s 2 + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k src off p n : Nat) (small : k < 60) (pc : b.pc = pcAt e k)
    (op : (instrs a.preset)[k]! = publish src (addr off)) (ptr : get b 2 + addr off = addr p)
    (value : get b src = addr n) (bound : n < 2^64) (hf : Fits p 8)
    (perm : ∀ q, Writable a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let c := (b.setMem (b.mem.write64 (addr p) (addr n))).advancePC
    Fragment e b c (writeLog e k p) ∧ e.prog.CodeLoaded c.mem ∧ Write b.mem.read8 p n c.mem.read8 := by
  intro c
  have store : e.prog.evalInst (publish src (addr off)) b = c := by
    have hc : b.mem.canWrite (get b 2 + addr off) 8 = true := by
      rw [ptr]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => perm _
        (allow _ (addr_within_sub hf (by decide : 0 + 8 ≤ 8) hj)))
    rw [storeStep _ _ _ _ hc,ptr,value]
  refine ⟨?_,codeAfterStore ha.1 hf _ (fun q h => ha.2.dataApart q (allow q h)) loaded,?_,?_⟩
  · apply one (i := ⟨k,small⟩) ha.1 loaded run pc
    all_goals simp only [op]
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · exact ⟨bound,(readLE_write64 b.mem p (addr n) hf).trans (Nat.mod_eq_of_lt bound)⟩
  · exact read8_write64_outside _ _ hf _


private theorem err2 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 56 b)
    (noneEq : ref m a = (2,none)) : Runs e m a b [quiet e 56, quiet e 57] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 2).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 57 := advancePcAt (s := put b 0 2) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨57,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 57 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 56) :=
    one (s := b) (i := ⟨56,by decide⟩) ha.1 loaded h.running pc rfl rfl
      (movZStep e.prog b 0 2) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · change ∀ x, b.mem.perm x = e.state.mem.perm x; rw [h.mem]; exact fun _ => rfl
  · change ∀ x, e.state.mem.isLazyFree x = false → b.mem.isLazyFree x = false
    rw [h.mem]; exact fun _ hx => hx
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    change Post m a 2 b.mem.read8
    rw [mem];exact postError noneEq

private theorem err4 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 58 b)
    (noneEq : ref m a = (4,none)) : Runs e m a b [quiet e 58, quiet e 59] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 4).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 59 := advancePcAt (s := put b 0 4) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨59,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 59 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 58) :=
    one (s := b) (i := ⟨58,by decide⟩) ha.1 loaded h.running pc rfl rfl
      (movZStep e.prog b 0 4) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · change ∀ x, b.mem.perm x = e.state.mem.perm x; rw [h.mem]; exact fun _ => rfl
  · change ∀ x, e.state.mem.isLazyFree x = false → b.mem.isLazyFree x = false
    rw [h.mem]; exact fun _ hx => hx
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    change Post m a 4 b.mem.read8
    rw [mem];exact postError noneEq

private theorem xorStep (p : Program) (s : State) (j : Nat) :
    p.evalInst (xorWord j) s = (put s j (get s j ^^^ get s 9)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,
    xorWord]

private theorem mergeStep (p : Program) (s : State) :
    p.evalInst mergeWord s = (put s 7 (get s 7 ||| get s 8)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,
    mergeWord]

private theorem flagStep (p : Program) (s : State) :
    p.evalInst setFlag ((s.setPState (AddWithCarry64 (get s 7) (~~~0) true).2).advancePC) =
      (put (s.setPState (AddWithCarry64 (get s 7) (~~~0) true).2).advancePC 4
        (if get s 7 = 0 then 1 else 0)).advancePC := by
  change (put _ 4 (if ConditionHolds .NE (AddWithCarry64 (get s 7) (~~~0) true).2 then 0 else 1)).advancePC = _
  have h : ConditionHolds .NE (AddWithCarry64 (get s 7) (~~~0) true).2 = !(decide (get s 7 = 0)) := by
    rw [← condEQ]
    rfl
  rw [h]
  split <;> simp_all


private theorem publishFlag {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 53 b)
    (v : Nat) (hv : v ≤ 1) (val : get b 4 = addr v)
    (hit : ref m a = (0,some v)) :
    Runs e m a b [writeLog e 53 a.out,quiet e 54,quiet e 55] := by
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have perm (q) (w : Writable a q) : b.mem.canWrite q 1 = true := by
    rw [h.mem]; exact (ha.2.writePerm q w).2
  obtain ⟨st1,loaded2,w⟩ := emit ha loaded h.running h.sp 53 4 0 a.out v
    (by decide) h.pc rfl ((BitVec.add_zero _).trans h.out) val
    (by omega) he.outFits perm (fun _ w => w)
  let c := (b.setMem (b.mem.write64 (addr a.out) (addr v))).advancePC
  have pc : c.pc = pcAt e 54 := advancePcAt (s := b.setMem _) h.pc
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 55 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨55,by decide⟩) ha.1 loaded2 pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 55 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 54) :=
    one (s := c) (i := ⟨54,by decide⟩) ha.1 loaded2 h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,st1 _ _ (third _ _ done),⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · intro x
    change (b.mem.write64 (addr a.out) (addr v)).perm x = _
    rw [perm_write64,h.mem]
  · intro x hx
    change (b.mem.write64 (addr a.out) (addr v)).isLazyFree x = _
    rw [h.mem]
    exact isLazyFree_write64_false _ _ _ _ hx
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    rw [mem] at w
    exact postHit hit hv w



private theorem plusStep (p : Program) (s : State) :
    p.evalInst plus s =
      ((put s 7 (get s 5 + get s 7)).setPState (AddWithCarry64 (get s 5) (get s 7) false).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, plus,regOp,shiftVal,shift64,addWithCarry64_false_res]

private theorem plusCarry (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x y false).2 = decide (¬ x.toNat + y.toNat < 2^64) := by
  simp only [ConditionHolds, AddWithCarry64, Bool.false_eq_true, ite_false, BitVec.msb_eq_decide,BitVec.zero_add,
    BitVec.toNat_add,BitVec.toNat_setWidth]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem differentStep (p : Program) (s : State) :
    p.evalInst setDifferent ((s.setPState (AddWithCarry64 (get s 7) (~~~0) true).2).advancePC) =
      (put (s.setPState (AddWithCarry64 (get s 7) (~~~0) true).2).advancePC 10
        (if get s 7 = 0 then 0 else 1)).advancePC := by
  change (put _ 10 (if ConditionHolds .EQ (AddWithCarry64 (get s 7) (~~~0) true).2 then 0 else 1)).advancePC = _
  simp only [condEQ,decide_eq_true_eq]

private theorem bothStep (p : Program) (s : State) :
    p.evalInst both s = (put s 4 (get s 4 &&& get s 10)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,both]

private theorem maskStep (p : Program) (s : State) (a : Args) (j : Nat) :
    p.evalInst (windowMask a.preset j) s =
      (put s j (get s j &&& addr (period a - 1))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalLogical,State.readReg,State.writeReg,windowMask,period]

private theorem shiftStep (p : Program) (s : State) (j : Nat) :
    p.evalInst (sh j) s = (put s j (get s j <<< 5)).advancePC := by rfl

private theorem subOneStep (p : Program) (s : State) :
    p.evalInst minusOne s = (put s 6 (get s 5 - 1)).advancePC := by
  change (put s 6 (AddWithCarry64 (get s 5) (~~~1) true).1).advancePC = _
  rw [subResult]

private theorem Ready.loaded {e : Env} {a : Args} {m : Lantern.Reference.Memory} {k : Nat} {b : State}
    (h : Ready e a k b) (ha : admitted e m a) : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded

def finishLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 11 ::
    quiet e 12 :: quiet e 13 :: quiet e 14 ::
    quiet e 15 :: quiet e 16 :: quiet e 17 ::
    readLog e 18 (row a (slot m a)+184) :: readLog e 19 (a.vote+16) :: quiet e 20 ::
    readLog e 21 (row a (slot m a)+192) :: readLog e 22 (a.vote+24) :: quiet e 23 ::
    quiet e 24 :: readLog e 25 (row a (slot m a)+200) :: readLog e 26 (a.vote+32) ::
    quiet e 27 :: quiet e 28 :: readLog e 29 (row a (slot m a)+208) ::
    readLog e 30 (a.vote+40) :: quiet e 31 :: quiet e 32 ::
    quiet e 33 :: quiet e 34 :: readLog e 35 (row a (slot m a-1)+184) ::
    readLog e 36 (a.vote+16) :: quiet e 37 :: readLog e 38 (row a (slot m a-1)+192) ::
    readLog e 39 (a.vote+24) :: quiet e 40 :: quiet e 41 ::
    readLog e 42 (row a (slot m a-1)+200) :: readLog e 43 (a.vote+32) :: quiet e 44 ::
    quiet e 45 :: readLog e 46 (row a (slot m a-1)+208) :: readLog e 47 (a.vote+40) ::
    quiet e 48 :: quiet e 49 :: quiet e 50 ::
    quiet e 51 :: quiet e 52 :: [writeLog e 53 a.out,quiet e 54,quiet e 55]

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.vote) :: quiet e 1 :: quiet e 2 ::
    (if slot m a = 0 then [writeLog e 53 a.out,quiet e 54,quiet e 55] else
      readLog e 3 (a.state+48) :: quiet e 4 :: quiet e 5 ::

      (if current m a ≤ slot m a then [quiet e 56,quiet e 57] else
        quiet e 6 :: quiet e 7 :: quiet e 8 ::

        (if ¬ slot m a + period a < 2^64 then [quiet e 58,quiet e 59] else
          quiet e 9 :: quiet e 10 ::
          (if slot m a + period a ≤ current m a then [quiet e 56,quiet e 57] else finishLog e m a))))

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s11 : State) (H11 : Ready e a 11 s11)
    (sl : get s11 5 = addr (slot m a)) (vt : get s11 1 = addr a.vote) (nz : slot m a ≠ 0)
    (hit : ref m a = (0,some (answer m a))) : Runs e m a s11 (finishLog e m a) := by
  let s12 := (put s11 6 (addr (slot m a - 1))).advancePC
  obtain ⟨step11,H12⟩ := logicalStep ha (s := s11) H11 6 (addr (slot m a - 1))
    (by decide) (by decide) (minusOne) rfl (by
      rw [subOneStep,sl,pred nz])
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl
  let s13 := (put s12 5 (addr ((slot m a) % period a))).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 5 (addr ((slot m a) % period a))
    (by decide) (by decide) (windowMask a.preset 5) rfl (by
      rw [maskStep _ _ a]; simp (config := {decide := true}) only [s12, getNext, getPutSame, getPutOther, getPc, getPS, sl, masked] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 6 (addr ((slot m a-1) % period a))).advancePC
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 6 (addr ((slot m a-1) % period a))
    (by decide) (by decide) (windowMask a.preset 6) rfl (by
      rw [maskStep _ _ a]; simp (config := {decide := true}) only [s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, sl, masked] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  let s15 := (put s14 5 (addr (offset a (slot m a)))).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 5 (addr (offset a (slot m a)))
    (by decide) (by decide) (sh 5) rfl (by
      rw [shiftStep]; simp (config := {decide := true}) only [s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, shifted] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  let s16 := (put s15 6 (addr (offset a (slot m a-1)))).advancePC
  obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 6 (addr (offset a (slot m a-1)))
    (by decide) (by decide) (sh 6) rfl (by
      rw [shiftStep]; simp (config := {decide := true}) only [s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, shifted] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
  let s17 := (put s16 5 (addr (row a (slot m a)))).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 5 (addr (row a (slot m a)))
    (by decide) (by decide) (regOp .ADD (r 5) (r 0) (r 5)) rfl (by
      rw [addRegStep,H16.right]; simp (config := {decide := true}) only [s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, rowAddr] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  let s18 := (put s17 6 (addr (row a (slot m a-1)))).advancePC
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 6 (addr (row a (slot m a-1)))
    (by decide) (by decide) (regOp .ADD (r 6) (r 0) (r 6)) rfl (by
      rw [addRegStep,H17.right]; simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, rowAddr] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  have next : get s18 6 = addr (row a (slot m a-1)) := by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have vote : get s18 1 = addr a.vote := by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, vt] <;> rfl
  have ptr0 : get s18 5 = addr (row a (slot m a)) := by simp (config := {decide := true}) only [s18, s17, s16, s15, s14, s13, s12, getNext, getPutSame, getPutOther, getPc, getPS, next] <;> rfl
  have cp0 : get s18 1 = addr a.vote := by simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, vote] <;> rfl
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 7 5 184 (row a (slot m a)+184)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, ptr0, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc]; exact Or.inl (addr_within_sub he.stateFits (by have := bounds a (slot m a);omega : (offset a (slot m a)+184)+8 ≤ beaconStateMinBytes a.preset) hj))
  let s19 := (put s18 7 (addr (u64At m (row a (slot m a)+184)))).advancePC
  obtain ⟨step19,H20⟩ := readStep ha (s := s19) H19 9 1 16 (a.vote+16)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s19, getNext, getPutSame, getPutOther, getPc, getPS, cp0, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 16+8 ≤ 128) hj))
  let s20 := (put s19 9 (addr (u64At m (a.vote+16)))).advancePC
  let s21 := (put s20 7 (diff m a (slot m a) 0)).advancePC
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 7 (diff m a (slot m a) 0)
    (by decide) (by decide) (xorWord 7) rfl (by
      rw [xorStep]; simp (config := {decide := true}) only [s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, diff] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step21,H22⟩ := readStep ha (s := s21) H21 8 5 192 (row a (slot m a)+192)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s21, s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, ptr0, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc]; exact Or.inl (addr_within_sub he.stateFits (by have := bounds a (slot m a);omega : (offset a (slot m a)+192)+8 ≤ beaconStateMinBytes a.preset) hj))
  let s22 := (put s21 8 (addr (u64At m (row a (slot m a)+192)))).advancePC
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 9 1 24 (a.vote+24)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s22, s21, s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, cp0, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 24+8 ≤ 128) hj))
  let s23 := (put s22 9 (addr (u64At m (a.vote+24)))).advancePC
  let s24 := (put s23 8 (diff m a (slot m a) 8)).advancePC
  obtain ⟨step23,H24⟩ := logicalStep ha (s := s23) H23 8 (diff m a (slot m a) 8)
    (by decide) (by decide) (xorWord 8) rfl (by
      rw [xorStep]; simp (config := {decide := true}) only [s23, s22, getNext, getPutSame, getPutOther, getPc, getPS, diff] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) rfl rfl
  let s25 := (put s24 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8)).advancePC
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step25,H26⟩ := readStep ha (s := s25) H25 8 5 200 (row a (slot m a)+200)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s25, s24, s23, s22, s21, s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, ptr0, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc]; exact Or.inl (addr_within_sub he.stateFits (by have := bounds a (slot m a);omega : (offset a (slot m a)+200)+8 ≤ beaconStateMinBytes a.preset) hj))
  let s26 := (put s25 8 (addr (u64At m (row a (slot m a)+200)))).advancePC
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 9 1 32 (a.vote+32)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s26, s25, s24, s23, s22, s21, s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, cp0, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 32+8 ≤ 128) hj))
  let s27 := (put s26 9 (addr (u64At m (a.vote+32)))).advancePC
  let s28 := (put s27 8 (diff m a (slot m a) 16)).advancePC
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 8 (diff m a (slot m a) 16)
    (by decide) (by decide) (xorWord 8) rfl (by
      rw [xorStep]; simp (config := {decide := true}) only [s27, s26, getNext, getPutSame, getPutOther, getPc, getPS, diff] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  let s29 := (put s28 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16)).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s28, s27, s26, s25, s24, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step29,H30⟩ := readStep ha (s := s29) H29 8 5 208 (row a (slot m a)+208)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, ptr0, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc]; exact Or.inl (addr_within_sub he.stateFits (by have := bounds a (slot m a);omega : (offset a (slot m a)+208)+8 ≤ beaconStateMinBytes a.preset) hj))
  let s30 := (put s29 8 (addr (u64At m (row a (slot m a)+208)))).advancePC
  obtain ⟨step30,H31⟩ := readStep ha (s := s30) H30 9 1 40 (a.vote+40)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, cp0, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 40+8 ≤ 128) hj))
  let s31 := (put s30 9 (addr (u64At m (a.vote+40)))).advancePC
  let s32 := (put s31 8 (diff m a (slot m a) 24)).advancePC
  obtain ⟨step31,H32⟩ := logicalStep ha (s := s31) H31 8 (diff m a (slot m a) 24)
    (by decide) (by decide) (xorWord 8) rfl (by
      rw [xorStep]; simp (config := {decide := true}) only [s31, s30, getNext, getPutSame, getPutOther, getPc, getPS, diff] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) rfl rfl
  let s33 := (put s32 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16 ||| diff m a (slot m a) 24)).advancePC
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 7 (diff m a (slot m a) 0 ||| diff m a (slot m a) 8 ||| diff m a (slot m a) 16 ||| diff m a (slot m a) 24)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s32, s31, s30, s29, s28, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  have bit0 : get s33 7 = mask m a (slot m a) := by simp (config := {decide := true}) only [s33, getNext, getPutSame, getPutOther, getPc, getPS, mask] <;> rfl
  let s34 := (s33.setPState (AddWithCarry64 (get s33 7) (~~~0) true).2).advancePC
  have step33 : Fragment e s33 s34 (quiet e 33) :=
    one (s := s33) (i := ⟨33,by decide⟩) ha.1 (H33.loaded ha) H33.running H33.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have H34 : Ready e a 34 s34 := H33.flags _
  let s35 := (put s34 4 (if mask m a (slot m a) = 0 then 1 else 0)).advancePC
  obtain ⟨step34,H35⟩ := logicalStep ha (s := s34) H34 4 (if mask m a (slot m a) = 0 then 1 else 0)
    (by decide) (by decide) (setFlag) rfl (by
      unfold s34;rw [flagStep,bit0])
    (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) rfl rfl
  have ptr1 : get s35 6 = addr (row a (slot m a-1)) := by simp (config := {decide := true}) only [s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, next] <;> rfl
  have cp1 : get s35 1 = addr a.vote := by simp (config := {decide := true}) only [s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, getNext, getPutSame, getPutOther, getPc, getPS, vote] <;> rfl
  obtain ⟨step35,H36⟩ := readStep ha (s := s35) H35 7 6 184 (row a (slot m a-1)+184)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, ptr1, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc]; exact Or.inl (addr_within_sub he.stateFits (by have := bounds a (slot m a-1);omega : (offset a (slot m a-1)+184)+8 ≤ beaconStateMinBytes a.preset) hj))
  let s36 := (put s35 7 (addr (u64At m (row a (slot m a-1)+184)))).advancePC
  obtain ⟨step36,H37⟩ := readStep ha (s := s36) H36 9 1 16 (a.vote+16)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s36, getNext, getPutSame, getPutOther, getPc, getPS, cp1, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 16+8 ≤ 128) hj))
  let s37 := (put s36 9 (addr (u64At m (a.vote+16)))).advancePC
  let s38 := (put s37 7 (diff m a (slot m a-1) 0)).advancePC
  obtain ⟨step37,H38⟩ := logicalStep ha (s := s37) H37 7 (diff m a (slot m a-1) 0)
    (by decide) (by decide) (xorWord 7) rfl (by
      rw [xorStep]; simp (config := {decide := true}) only [s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, diff] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step38,H39⟩ := readStep ha (s := s38) H38 8 6 192 (row a (slot m a-1)+192)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s38, s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, ptr1, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc]; exact Or.inl (addr_within_sub he.stateFits (by have := bounds a (slot m a-1);omega : (offset a (slot m a-1)+192)+8 ≤ beaconStateMinBytes a.preset) hj))
  let s39 := (put s38 8 (addr (u64At m (row a (slot m a-1)+192)))).advancePC
  obtain ⟨step39,H40⟩ := readStep ha (s := s39) H39 9 1 24 (a.vote+24)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s39, s38, s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, cp1, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 24+8 ≤ 128) hj))
  let s40 := (put s39 9 (addr (u64At m (a.vote+24)))).advancePC
  let s41 := (put s40 8 (diff m a (slot m a-1) 8)).advancePC
  obtain ⟨step40,H41⟩ := logicalStep ha (s := s40) H40 8 (diff m a (slot m a-1) 8)
    (by decide) (by decide) (xorWord 8) rfl (by
      rw [xorStep]; simp (config := {decide := true}) only [s40, s39, getNext, getPutSame, getPutOther, getPc, getPS, diff] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩) rfl rfl
  let s42 := (put s41 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8)).advancePC
  obtain ⟨step41,H42⟩ := logicalStep ha (s := s41) H41 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s41, s40, s39, s38, s37, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step42,H43⟩ := readStep ha (s := s42) H42 8 6 200 (row a (slot m a-1)+200)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s42, s41, s40, s39, s38, s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, ptr1, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc]; exact Or.inl (addr_within_sub he.stateFits (by have := bounds a (slot m a-1);omega : (offset a (slot m a-1)+200)+8 ≤ beaconStateMinBytes a.preset) hj))
  let s43 := (put s42 8 (addr (u64At m (row a (slot m a-1)+200)))).advancePC
  obtain ⟨step43,H44⟩ := readStep ha (s := s43) H43 9 1 32 (a.vote+32)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s43, s42, s41, s40, s39, s38, s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, cp1, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 32+8 ≤ 128) hj))
  let s44 := (put s43 9 (addr (u64At m (a.vote+32)))).advancePC
  let s45 := (put s44 8 (diff m a (slot m a-1) 16)).advancePC
  obtain ⟨step44,H45⟩ := logicalStep ha (s := s44) H44 8 (diff m a (slot m a-1) 16)
    (by decide) (by decide) (xorWord 8) rfl (by
      rw [xorStep]; simp (config := {decide := true}) only [s44, s43, getNext, getPutSame, getPutOther, getPc, getPS, diff] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩) rfl rfl
  let s46 := (put s45 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16)).advancePC
  obtain ⟨step45,H46⟩ := logicalStep ha (s := s45) H45 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s45, s44, s43, s42, s41, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step46,H47⟩ := readStep ha (s := s46) H46 8 6 208 (row a (slot m a-1)+208)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, ptr1, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc]; exact Or.inl (addr_within_sub he.stateFits (by have := bounds a (slot m a-1);omega : (offset a (slot m a-1)+208)+8 ≤ beaconStateMinBytes a.preset) hj))
  let s47 := (put s46 8 (addr (u64At m (row a (slot m a-1)+208)))).advancePC
  obtain ⟨step47,H48⟩ := readStep ha (s := s47) H47 9 1 40 (a.vote+40)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, getNext, getPutSame, getPutOther, getPc, getPS, cp1, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 40+8 ≤ 128) hj))
  let s48 := (put s47 9 (addr (u64At m (a.vote+40)))).advancePC
  let s49 := (put s48 8 (diff m a (slot m a-1) 24)).advancePC
  obtain ⟨step48,H49⟩ := logicalStep ha (s := s48) H48 8 (diff m a (slot m a-1) 24)
    (by decide) (by decide) (xorWord 8) rfl (by
      rw [xorStep]; simp (config := {decide := true}) only [s48, s47, getNext, getPutSame, getPutOther, getPc, getPS, diff] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩) rfl rfl
  let s50 := (put s49 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16 ||| diff m a (slot m a-1) 24)).advancePC
  obtain ⟨step49,H50⟩ := logicalStep ha (s := s49) H49 7 (diff m a (slot m a-1) 0 ||| diff m a (slot m a-1) 8 ||| diff m a (slot m a-1) 16 ||| diff m a (slot m a-1) 24)
    (by decide) (by decide) (mergeWord) rfl (by
      rw [mergeStep]; simp (config := {decide := true}) only [s49, s48, s47, s46, s45, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩) rfl rfl
  have bit1 : get s50 7 = mask m a (slot m a-1) := by simp (config := {decide := true}) only [s50, getNext, getPutSame, getPutOther, getPc, getPS, mask] <;> rfl
  let s51 := (s50.setPState (AddWithCarry64 (get s50 7) (~~~0) true).2).advancePC
  have step50 : Fragment e s50 s51 (quiet e 50) :=
    one (s := s50) (i := ⟨50,by decide⟩) ha.1 (H50.loaded ha) H50.running H50.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩)
  have H51 : Ready e a 51 s51 := H50.flags _
  let s52 := (put s51 10 (if mask m a (slot m a-1) = 0 then 0 else 1)).advancePC
  obtain ⟨step51,H52⟩ := logicalStep ha (s := s51) H51 10 (if mask m a (slot m a-1) = 0 then 0 else 1)
    (by decide) (by decide) (setDifferent) rfl (by
      unfold s51;rw [differentStep,bit1])
    (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩) rfl rfl
  have v4 : get s52 4 = (if mask m a (slot m a) = 0 then 1 else 0) := by simp (config := {decide := true}) only [s52, s51, s50, s49, s48, s47, s46, s45, s44, s43, s42, s41, s40, s39, s38, s37, s36, s35, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  have v10 : get s52 10 = (if mask m a (slot m a-1) = 0 then 0 else 1) := by simp (config := {decide := true}) only [s52, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  let s53 := (put s52 4 (addr (answer m a))).advancePC
  obtain ⟨step52,H53⟩ := logicalStep ha (s := s52) H52 4 (addr (answer m a))
    (by decide) (by decide) (both) rfl (by
      rw [bothStep,v4,v10]; exact congrArg (fun z => (put s52 4 z).advancePC) (flag m a))
    (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := publishFlag he ha s53 H53 (answer m a) (flagBound ..) (by simp (config := {decide := true}) only [s53, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl) hit
  exact ⟨f,step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (step32 _ _ (step33 _ _ (step34 _ _ (step35 _ _ (step36 _ _ (step37 _ _ (step38 _ _ (step39 _ _ (step40 _ _ (step41 _ _ (step42 _ _ (step43 _ _ (step44 _ _ (step45 _ _ (step46 _ _ (step47 _ _ (step48 _ _ (step49 _ _ (step50 _ _ (step51 _ _ (step52 _ _ (walk)))))))))))))))))))))))))))))))))))))))))),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have vote : get s0 1 = addr a.vote := ha.2.argRegs 1 (by simp [argsList])
  unfold footprint
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 5 1 0 (a.vote)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, vote, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inr (addr_within_sub he.voteFits (by decide : 0+8 ≤ 128) hj))
  let s1 := (put s0 5 (addr (slot m a))).advancePC
  let s2 := (put s1 4 (1)).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 4 (1)
    (by decide) (by decide) (movZ 4 1) rfl (by
      exact movZStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  have step2 : Fragment e s2 (e.prog.evalInst (.cbz .W64 false (r 5) 204) s2) (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) ha.1 (H2.mem.symm ▸ ha.2.loaded) H2.running H2.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  have br2 : e.prog.evalInst (.cbz .W64 false (r 5) 204) s2 =
      if slot m a = 0 then s2.setPC (s2.pc+204) else s2.advancePC := by
    change (if get s2 5 == 0 then s2.setPC (s2.pc+204) else s2.advancePC) = _
    have eq : get s2 5 = addr (slot m a) := by simp (config := {decide := true}) only [s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
    simp only [eq,beq_iff_eq,← BitVec.toNat_inj, wordNat (slotLt ..),BitVec.toNat_zero] <;> rfl
  rw [br2] at step2
  by_cases b2 : slot m a = 0
  · rw [ite_eq_left b2]
    rw [ite_eq_left (b2)] at step2
    let s53 := s2.setPC (s2.pc+(204))
    have H53 : Ready e a 53 s53 := H2.jump (204) (by decide)
    obtain ⟨f,walk,post⟩ := publishFlag he ha s53 H53 1 (by decide) (by simp (config := {decide := true}) only [s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s53] <;> rfl) (by rw [ref,ite_eq_left b2];rfl)
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (walk))),post⟩
  rw [ite_eq_right b2]
  rw [ite_eq_right (b2)] at step2
  let s3 := s2.advancePC
  have H3 : Ready e a 3 s3 := H2.follow
  obtain ⟨step3,H4⟩ := readStep ha (s := s3) H3 6 0 48 (a.state+48)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, base, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => Or.inl (addr_within_sub he.stateFits (by cases a.preset <;> decide : 48+8 ≤ beaconStateMinBytes a.preset) hj))
  let s4 := (put s3 6 (addr (current m a))).advancePC
  let s5 := (s4.setPState (AddWithCarry64 (addr (slot m a)) (~~~(addr (current m a))) true).2).advancePC
  have step4 : Fragment e s4 s5 (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 (H4.mem.symm ▸ ha.2.loaded) H4.running H4.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 5) (r 6)) s4 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s5] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  have H5 : Ready e a 5 s5 := H4.flags _
  have step5 : Fragment e s5 (e.prog.evalInst (.bCond .CS 204) s5) (quiet e 5) :=
    one (s := s5) (i := ⟨5,by decide⟩) ha.1 (H5.mem.symm ▸ ha.2.loaded) H5.running H5.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  have br5 : e.prog.evalInst (.bCond .CS 204) s5 =
      if current m a ≤ slot m a then s5.setPC (s5.pc+204) else s5.advancePC := by
    change (if ConditionHolds .CS (AddWithCarry64 (addr (slot m a)) (~~~(addr (current m a))) true).2 then s5.setPC (s5.pc+204) else s5.advancePC) = _
    simp only [ConditionHolds,subC,wordNat (slotLt ..),wordNat (currentLt ..),decide_eq_true_eq]
  rw [br5] at step5
  by_cases b5 : current m a ≤ slot m a
  · rw [ite_eq_left b5]
    rw [ite_eq_left (b5)] at step5
    let s56 := s5.setPC (s5.pc+(204))
    have H56 : Ready e a 56 s56 := H5.jump (204) (by decide)
    obtain ⟨f,walk,post⟩ := err2 ha s56 H56 (by rw [ref,ite_eq_right b2,ite_eq_left b5];rfl)
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (walk)))))),post⟩
  rw [ite_eq_right b5]
  rw [ite_eq_right (b5)] at step5
  let s6 := s5.advancePC
  have H6 : Ready e a 6 s6 := H5.follow
  let s7 := (put s6 7 (addr (period a))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 7 (addr (period a))
    (by decide) (by decide) (movZ 7 (BitVec.ofNat 16 (slotsPerHistoricalRoot a.preset))) rfl (by
      rw [movZStep]; unfold period;cases a.preset <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let s8 := ((put s7 7 (addr (slot m a + period a))).setPState
    (AddWithCarry64 (addr (slot m a)) (addr (period a)) false).2).advancePC
  have step7 : Fragment e s7 s8 (quiet e 7) :=
    one (s := s7) (i := ⟨7,by decide⟩) ha.1 (H7.loaded ha) H7.running H7.pc rfl rfl (by
      change e.prog.evalInst plus s7 = _
      rw [plusStep]
      simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s8, ← BitVec.ofNat_add] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  have H8 : Ready e a 8 s8 :=
    ⟨advancePcAt (s := s7) H7.pc,H7.running,H7.mem,H7.sp,H7.fp,H7.right,H7.out,by
      intro j lo up
      simp only [s8,getNext,getPS,getPutOther _ _ _ _ (apartReg lo up (by decide : 7 < 18))]
      exact H7.saved j lo up⟩
  have step8 : Fragment e s8 (e.prog.evalInst (.bCond .CS 200) s8) (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) ha.1 (H8.mem.symm ▸ ha.2.loaded) H8.running H8.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  have br8 : e.prog.evalInst (.bCond .CS 200) s8 =
      if ¬ slot m a + period a < 2^64 then s8.setPC (s8.pc+200) else s8.advancePC := by
    change (if ConditionHolds .CS (AddWithCarry64 (addr (slot m a)) (addr (period a)) false).2 then s8.setPC (s8.pc+200) else s8.advancePC) = _
    simp only [plusCarry,wordNat (slotLt ..),wordNat (periodLt ..),decide_eq_true_eq]
  rw [br8] at step8
  by_cases b8 : ¬ slot m a + period a < 2^64
  · rw [ite_eq_left b8]
    rw [ite_eq_left (b8)] at step8
    let s58 := s8.setPC (s8.pc+(200))
    have H58 : Ready e a 58 s58 := H8.jump (200) (by decide)
    obtain ⟨f,walk,post⟩ := err4 ha s58 H58 (by rw [ref,ite_eq_right b2,ite_eq_right b5,ite_eq_left b8];rfl)
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (walk))))))))),post⟩
  rw [ite_eq_right b8]
  rw [ite_eq_right (b8)] at step8
  let s9 := s8.advancePC
  have H9 : Ready e a 9 s9 := H8.follow
  let s10 := (s9.setPState (AddWithCarry64 (addr (slot m a + period a)) (~~~(addr (current m a))) true).2).advancePC
  have step9 : Fragment e s9 s10 (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) ha.1 (H9.mem.symm ▸ ha.2.loaded) H9.running H9.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 7) (r 6)) s9 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s10] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have H10 : Ready e a 10 s10 := H9.flags _
  have step10 : Fragment e s10 (e.prog.evalInst (.bCond .LS 184) s10) (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) ha.1 (H10.mem.symm ▸ ha.2.loaded) H10.running H10.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have br10 : e.prog.evalInst (.bCond .LS 184) s10 =
      if slot m a + period a ≤ current m a then s10.setPC (s10.pc+184) else s10.advancePC := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr (slot m a + period a)) (~~~(addr (current m a))) true).2 then s10.setPC (s10.pc+184) else s10.advancePC) = _
    simp only [condLS,wordNat (by omega : slot m a + period a < 2^64),wordNat (currentLt ..),decide_eq_true_eq]
  rw [br10] at step10
  by_cases b10 : slot m a + period a ≤ current m a
  · rw [ite_eq_left b10]
    rw [ite_eq_left (b10)] at step10
    let s56 := s10.setPC (s10.pc+(184))
    have H56 : Ready e a 56 s56 := H10.jump (184) (by decide)
    obtain ⟨f,walk,post⟩ := err2 ha s56 H56 (by rw [ref,ite_eq_right b2,ite_eq_right b5,ite_eq_right b8,ite_eq_left b10];rfl)
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (walk))))))))))),post⟩
  rw [ite_eq_right b10]
  rw [ite_eq_right (b10)] at step10
  let s11 := s10.advancePC
  have H11 : Ready e a 11 s11 := H10.follow
  obtain ⟨f,walk,post⟩ := finish he ha s11 H11 (by simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (by simp (config := {decide := true}) only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, vote] <;> rfl) b2 (by rw [ref,ite_eq_right b2,ite_eq_right b5,ite_eq_right b8,ite_eq_right b10];rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (walk))))))))))),post⟩

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ beaconStateMinBytes a.preset ∧ x = ⟨false,addr (a.state+d),8⟩) ∨
      (∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.vote+d),8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ 8 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ beaconStateMinBytes a.preset ∧ x = ⟨false,addr (a.state+d),8⟩) ∨
      (∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.vote+d),8⟩)) :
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


private theorem Safe.out {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (writeLog e i (a.out+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ beaconStateMinBytes a.preset) :
    Safe e a (readLog e i (a.state+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.slot {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 128) :
    Safe e a (readLog e i (a.vote+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have b0 := bounds a (slot m a)
  have b1 := bounds a (slot m a-1)
  unfold footprint stepBound
  simp only [finishLog,row,Nat.add_assoc]
  split
  · exact ((((((nil.skip 55).skip 54).out 53 0 (by decide)).skip 2).skip 1).slot 0 0 (by decide)).raise (by decide)
  split
  · exact ((((((((nil.skip 57).skip 56).skip 5).skip 4).store 3 48 (by cases a.preset <;> decide)).skip 2).skip 1).slot 0 0 (by decide)).raise (by decide)
  split
  · exact (((((((((((nil.skip 59).skip 58).skip 8).skip 7).skip 6).skip 5).skip 4).store 3 48 (by cases a.preset <;> decide)).skip 2).skip 1).slot 0 0 (by decide)).raise (by decide)
  split
  · exact (((((((((((((nil.skip 57).skip 56).skip 10).skip 9).skip 8).skip 7).skip 6).skip 5).skip 4).store 3 48 (by cases a.preset <;> decide)).skip 2).skip 1).slot 0 0 (by decide)).raise (by decide)
  · exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((nil.skip 55).skip 54).out 53 0 (by decide)).skip 52).skip 51).skip 50).skip 49).skip 48).slot 47 40 (by decide)).store 46 (offset a (slot m a-1)+208) (by omega)).skip 45).skip 44).slot 43 32 (by decide)).store 42 (offset a (slot m a-1)+200) (by omega)).skip 41).skip 40).slot 39 24 (by decide)).store 38 (offset a (slot m a-1)+192) (by omega)).skip 37).slot 36 16 (by decide)).store 35 (offset a (slot m a-1)+184) (by omega)).skip 34).skip 33).skip 32).skip 31).slot 30 40 (by decide)).store 29 (offset a (slot m a)+208) (by omega)).skip 28).skip 27).slot 26 32 (by decide)).store 25 (offset a (slot m a)+200) (by omega)).skip 24).skip 23).slot 22 24 (by decide)).store 21 (offset a (slot m a)+192) (by omega)).skip 20).slot 19 16 (by decide)).store 18 (offset a (slot m a)+184) (by omega)).skip 17).skip 16).skip 15).skip 14).skip 13).skip 12).skip 11).skip 10).skip 9).skip 8).skip 7).skip 6).skip 5).skip 4).store 3 48 (by cases a.preset <;> decide)).skip 2).skip 1).slot 0 0 (by decide)).raise (by decide)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits hd (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.stateFits hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.voteFits hd (List.mem_range.mp hj))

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
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have st (d : Nat) (hd : d+8 ≤ beaconStateMinBytes a.preset) :
      u64At m₁ (a.state+d) = u64At m₂ (a.state+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.state+d+j) = addr (a.state+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.stateFits hd hj)
  have sl (d : Nat) (hd : d+8 ≤ 128) :
      u64At m₁ (a.vote+d) = u64At m₂ (a.vote+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.vote+d+j) = addr (a.vote+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (addr_within_sub he.voteFits hd hj)

  have cur : current m₁ a = current m₂ a := st 48 (by cases a.preset <;> decide)
  have v : slot m₁ a = slot m₂ a := sl 0 (by decide)
  simp only [footprint,finishLog,cur,v,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.AttestationSameSlot.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2020000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 240 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.vote)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 240
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 240 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 240),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 240 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 240 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 240))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 240 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x1be8) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 128) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_is_attestation_same_slot

namespace Lantern.ARM64.lantern_is_attestation_same_slot

abbrev machine := Lantern.Proofs.ARM64.lantern_is_attestation_same_slot.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_is_attestation_same_slot.stepBound

theorem equal : Lantern.Reference.AttestationSameSlot.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_is_attestation_same_slot.equal

theorem publicTrace : Lantern.Reference.AttestationSameSlot.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_is_attestation_same_slot.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.AttestationSameSlot.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_is_attestation_same_slot.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_is_attestation_same_slot.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_is_attestation_same_slot.controlTrace

end Lantern.ARM64.lantern_is_attestation_same_slot
