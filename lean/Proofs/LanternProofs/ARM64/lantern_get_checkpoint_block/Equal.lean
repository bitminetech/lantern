import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.GetCheckpointBlock
import LanternModels.ARM64.lantern_get_checkpoint_blockImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_get_checkpoint_block

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetCheckpointBlock
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_m : Lantern.Reference.Memory) (a : Args) := 28*a.size+22

def words (p : Shape) := match p with
  | .mainnet => lantern_get_checkpoint_block.words0
  | .mainnetG => lantern_get_checkpoint_block.words0
  | .minimal => lantern_get_checkpoint_block.words1
  | .minimalG => lantern_get_checkpoint_block.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev nodeAddr : Instr := .dataProc3 .W64 .MADD (r 5) (r 1) (r 8) (r 4)
private abbrev publish (src : Nat) (off : BitVec 64) : Instr := .str .X64 (r src) (.Offset (r 3) off)
private abbrev testLast : Instr := .addSubImm .W64 .ADDS .xzr (r 1) 1 false


private def amount (p : Shape) : Nat := if p.bytes = 576 then 5 else 3

private abbrev scale (p : Shape) : Instr :=
  .bitfield .W64 .UBFM (r 10) (r 9) (64 - amount p) (63 - amount p)
private abbrev limit (p : Shape) : Instr := .bitfield .W64 .UBFM (r 9) (r 9) (64 - amount p) 63
private abbrev branch : Instr := .cbz .W64 true (r 9) 136
private abbrev xorWord (j : Nat) : Instr := .logicalShift .W64 .EOR (r j) (r j) (r 6) .LSL 0
private abbrev mergeWord : Instr := .logicalShift .W64 .ORR (r 9) (r 9) (r 7) .LSL 0

private abbrev cursor : Instr := .dataProc3 .W64 .MADD (r 5) (r 11) (r 8) (r 4)
private abbrev empty : Instr := .cbz .W64 false (r 11) 108
private abbrev again : Instr := .cbz .W64 true (r 9) (-72)
private abbrev selectRow : Instr := .logicalShift .W64 .ORR (r 1) .xzr (r 11) .LSL 0

def instrs (p : Shape) : Array Instr :=
  #[field 9 2 0,scale p,limit p,branch,field 4 0 264,regOp .ADD (r 4) (r 0) (r 4),
    movZ 8 (BitVec.ofNat 16 p.bytes),field 11 0 272,empty,immOp .SUB 11 11 1,cursor,
    field 9 5 0,field 6 1 0,xorWord 9,field 7 5 8,field 6 1 8,xorWord 7,mergeWord,
    field 7 5 16,field 6 1 16,xorWord 7,mergeWord,field 7 5 24,field 6 1 24,xorWord 7,mergeWord,
    again,selectRow,nodeAddr,field 6 5 64,
    regOp .SUBS .xzr (r 6) (r 10),.bCond .LS 32,field 1 5 80,testLast,.bCond .NE (-24),
    movZ 0 33,retInst,movZ 0 4,retInst,field 4 5 0,field 6 5 8,field 7 5 16,field 8 5 24,
    publish 4 0,publish 6 8,publish 7 16,publish 8 24,movZ 0 0,retInst]

theorem decoded (p : Shape) (i : Fin 49) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Shape) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 196
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.shape ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Shape} (h : Image e p) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 49} (pc : s.pc = pcAt e i.val) :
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

private theorem codeAfterStore {e : Env} {p : Shape} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 196 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 196 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 49}
    {p : Shape} (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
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
  right : get s 0 = addr a.store
  out : get s 3 = addr a.out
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
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 3)
    (hi : i < 49) (op : (instrs a.shape)[i]! = field dst base (addr off))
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
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 3)
    (hi : i < 49) (op : Instr) (hw : (instrs a.shape)[i]! = op)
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


private theorem storeStep (p : Program) (s : State) (src : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s 3 + off) 8 = true) :
    p.evalInst (publish src off) s =
      (s.setMem (s.mem.write64 (get s 3 + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 3#5) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k src off p n : Nat) (small : k < 49) (pc : b.pc = pcAt e k)
    (op : (instrs a.shape)[k]! = publish src (addr off)) (ptr : get b 3 + addr off = addr p)
    (value : get b src = addr n) (bound : n < 2^64) (hf : Fits p 8)
    (perm : ∀ q, Writable a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let c := (b.setMem (b.mem.write64 (addr p) (addr n))).advancePC
    Fragment e b c (writeLog e k p) ∧ e.prog.CodeLoaded c.mem ∧ Write b.mem.read8 p n c.mem.read8 := by
  intro c
  have store : e.prog.evalInst (publish src (addr off)) b = c := by
    have hc : b.mem.canWrite (get b 3 + addr off) 8 = true := by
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


private theorem err33 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 35 b)
    (noneEq : ref m a = (33,none)) : Runs e m a b [quiet e 35, quiet e 36] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 33).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 36 := advancePcAt (s := put b 0 33) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨36,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 36 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 35) :=
    one (s := b) (i := ⟨35,by decide⟩) ha.1 loaded h.running pc rfl rfl
      (movZStep e.prog b 0 33) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · change ∀ x, b.mem.perm x = e.state.mem.perm x; rw [h.mem]; exact fun _ => rfl
  · change ∀ x, e.state.mem.isLazyFree x = false → b.mem.isLazyFree x = false
    rw [h.mem]; exact fun _ hx => hx
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : b.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
    change Post m a 33 b.mem.read8
    rw [mem];exact postError he noneEq

private theorem err4 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 37 b)
    (noneEq : ref m a = (4,none)) : Runs e m a b [quiet e 37, quiet e 38] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  let d := (put b 0 4).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 38 := advancePcAt (s := put b 0 4) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨38,by decide⟩) ha.1 loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 38 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 37) :=
    one (s := b) (i := ⟨37,by decide⟩) ha.1 loaded h.running pc rfl rfl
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
    rw [mem];exact postError he noneEq


private theorem amountEq (a : Args) : amount a.shape = ComputeStartSlotAtEpoch.log2SlotsPerEpoch a.preset := by
  unfold amount
  rw [shapeBytes]
  cases a.preset <;> rfl

private theorem scaleStep (p : Program) (s : State) (k : Shape) :
    p.evalInst (scale k) s = (put s 10 (get s 9 <<< amount k)).advancePC := by
  cases k <;> rfl

private theorem limitStep (p : Program) (s : State) (k : Shape) :
    p.evalInst (limit k) s = (put s 9 (get s 9 >>> (64 - amount k))).advancePC := by
  cases k <;> rfl

private theorem branchStep (p : Program) (s : State) :
    p.evalInst branch s =
      if get s 9 ≠ 0 then s.setPC (s.pc + 136) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq, ne_eq]

private theorem xorStep (p : Program) (s : State) (j : Nat) :
    p.evalInst (xorWord j) s = (put s j (get s j ^^^ get s 6)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,
    xorWord]

private theorem mergeStep (p : Program) (s : State) :
    p.evalInst mergeWord s = (put s 9 (get s 9 ||| get s 7)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg, State.writeReg,
    mergeWord]


def finishLog (e : Env) (a : Args) (i : Nat) : List Event :=
  [readLog e 39 (row a i),readLog e 40 (row a i+8),readLog e 41 (row a i+16),
   readLog e 42 (row a i+24),writeLog e 43 a.out,writeLog e 44 (a.out+8),
   writeLog e 45 (a.out+16),writeLog e 46 (a.out+24),quiet e 47,quiet e 48]

private structure Publishing (e : Env) (a : Args) (s : State) (k : Nat) : Prop where
  pc : s.pc = pcAt e k
  loaded : e.prog.CodeLoaded s.mem
  perm : ∀ q, Writable a q → s.mem.canWrite q 1 = true
  running : s.status = .Running
  sp : s.sp = e.state.sp
  out : get s 3 = addr a.out
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  fp : floatingState s = floatingState e.state
  rights : ∀ q, s.mem.perm q = e.state.mem.perm q
  lazyOk : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false

private theorem storeNext {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {s : State} {k : Nat} (h : Publishing e a s k) (src off n : Nat) (small : k < 49)
    (op : (instrs a.shape)[k]! = publish src (addr off))
    (val : get s src = addr n) (bound : n < 2^64) (fit : Fits a.out 32) (room : off + 8 ≤ 32) :
    ∃ t, Fragment e s t (writeLog e k (a.out + off)) ∧ Publishing e a t (k+1) ∧
      Write s.mem.read8 (a.out + off) n t.mem.read8 ∧ ∀ j, get t j = get s j := by
  obtain ⟨st,loaded,w⟩ := emit ha (b := s) h.loaded h.running h.sp k src off
    (a.out+off) n small h.pc op (by rw [h.out,← BitVec.ofNat_add]) val bound
    (by unfold Fits at *; omega) h.perm (by unfold Writable Within; intros;omega)
  let t := (s.setMem (s.mem.write64 (addr (a.out+off)) (addr n))).advancePC
  refine ⟨t,st,⟨advancePcAt (s := s.setMem _) h.pc,loaded,?_,h.running,h.sp,h.out,h.saved,h.fp,?_,?_⟩,w,fun _ => rfl⟩
  · intro q hw
    change (s.mem.write64 (addr (a.out+off)) (addr n)).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using h.perm q hw
  · intro q
    exact (perm_write64 _ _ _ _).trans (h.rights q)
  · intro q hq
    exact isLazyFree_write64_false _ _ _ _ (h.lazyOk q hq)

private theorem finish {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s39 : State) (H39 : Ready e a 39 s39)
    (i : Nat) (live : i < a.size) (ptr : get s39 5 = addr (row a i)) (_cp : get s39 2 = addr a.slot)
    (hit : ref m a = (0,some i)) : Runs e m a s39 (finishLog e a i) := by
  have fit := bounds he live
  obtain ⟨s40,eq39⟩ : ∃ s, s = (put s39 4 (addr (u64At m (row a i+0)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step39,H40⟩ := readStep ha (s := s39) H39 4 5 0 (row a i+0)
    (by decide) (by decide) rfl (by rw [ptr,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+0)+8 ≤ a.extent) hj))
  rw [← eq39] at step39 H40
  have v40_4 : get s40 4 = addr (u64At m (row a i+0)) := by rw [eq39,getNext,getPutSame _ _ _ (by decide)]
  have v40_5 : get s40 5 = addr (row a i) := by rw [eq39,getNext,getPutOther _ _ _ _ (by decide),ptr]
  obtain ⟨s41,eq40⟩ : ∃ s, s = (put s40 6 (addr (u64At m (row a i+8)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step40,H41⟩ := readStep ha (s := s40) H40 6 5 8 (row a i+8)
    (by decide) (by decide) rfl (by rw [v40_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+8)+8 ≤ a.extent) hj))
  rw [← eq40] at step40 H41
  have v41_4 : get s41 4 = addr (u64At m (row a i+0)) := by rw [eq40,getNext,getPutOther _ _ _ _ (by decide),v40_4]
  have v41_6 : get s41 6 = addr (u64At m (row a i+8)) := by rw [eq40,getNext,getPutSame _ _ _ (by decide)]
  have v41_5 : get s41 5 = addr (row a i) := by rw [eq40,getNext,getPutOther _ _ _ _ (by decide),v40_5]
  obtain ⟨s42,eq41⟩ : ∃ s, s = (put s41 7 (addr (u64At m (row a i+16)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step41,H42⟩ := readStep ha (s := s41) H41 7 5 16 (row a i+16)
    (by decide) (by decide) rfl (by rw [v41_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+16)+8 ≤ a.extent) hj))
  rw [← eq41] at step41 H42
  have v42_4 : get s42 4 = addr (u64At m (row a i+0)) := by rw [eq41,getNext,getPutOther _ _ _ _ (by decide),v41_4]
  have v42_6 : get s42 6 = addr (u64At m (row a i+8)) := by rw [eq41,getNext,getPutOther _ _ _ _ (by decide),v41_6]
  have v42_7 : get s42 7 = addr (u64At m (row a i+16)) := by rw [eq41,getNext,getPutSame _ _ _ (by decide)]
  have v42_5 : get s42 5 = addr (row a i) := by rw [eq41,getNext,getPutOther _ _ _ _ (by decide),v41_5]
  obtain ⟨s43,eq42⟩ : ∃ s, s = (put s42 8 (addr (u64At m (row a i+24)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step42,H43⟩ := readStep ha (s := s42) H42 8 5 24 (row a i+24)
    (by decide) (by decide) rfl (by rw [v42_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+24)+8 ≤ a.extent) hj))
  rw [← eq42] at step42 H43
  have v43_4 : get s43 4 = addr (u64At m (row a i+0)) := by rw [eq42,getNext,getPutOther _ _ _ _ (by decide),v42_4]
  have v43_6 : get s43 6 = addr (u64At m (row a i+8)) := by rw [eq42,getNext,getPutOther _ _ _ _ (by decide),v42_6]
  have v43_7 : get s43 7 = addr (u64At m (row a i+16)) := by rw [eq42,getNext,getPutOther _ _ _ _ (by decide),v42_7]
  have v43_8 : get s43 8 = addr (u64At m (row a i+24)) := by rw [eq42,getNext,getPutSame _ _ _ (by decide)]


  have init : Publishing e a s43 43 := by
    refine ⟨H43.pc,H43.mem.symm ▸ ha.2.loaded,?_,H43.running,H43.sp,H43.out,H43.saved,H43.fp,?_,?_⟩
    · intro q w;rw [H43.mem];exact (ha.2.writePerm q w).2
    · intro q;rw [H43.mem]
    · intro q h;rw [H43.mem];exact h
  obtain ⟨s44,step43,P44,w0,keep44⟩ := storeNext ha init 4 0
    (u64At m (row a i+0)) (by decide) rfl v43_4 (SeenSize.u64At_lt ..) he.outFits (by decide)
  obtain ⟨s45,step44,P45,w1,keep45⟩ := storeNext ha P44 6 8
    (u64At m (row a i+8)) (by decide) rfl (by rw [keep44,v43_6]) (SeenSize.u64At_lt ..) he.outFits (by decide)
  obtain ⟨s46,step45,P46,w2,keep46⟩ := storeNext ha P45 7 16
    (u64At m (row a i+16)) (by decide) rfl (by rw [keep45,keep44,v43_7]) (SeenSize.u64At_lt ..) he.outFits (by decide)
  obtain ⟨s47,step46,P47,w3,keep47⟩ := storeNext ha P46 8 24
    (u64At m (row a i+24)) (by decide) rfl (by rw [keep46,keep45,keep44,v43_8]) (SeenSize.u64At_lt ..) he.outFits (by decide)
  let c := s47
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 48 := advancePcAt (s := put c 0 0) P47.pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get s47 k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact P47.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨48,by decide⟩) ha.1 P47.loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) P47.running
    fetched (by rfl) (by rw [last]; exact P47.running)
  have obs : e.mkEvent retInst d = quiet e 48 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,P47.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 47) :=
    one (s := c) (i := ⟨47,by decide⟩) ha.1 P47.loaded P47.running P47.pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨P47.pc,P47.sp,rfl,rfl⟩)
  refine ⟨f,step39 _ _ (step40 _ _ (step41 _ _ (step42 _ _ (step43 _ _ (step44 _ _ (step45 _ _ (step46 _ _ (third _ _ done)))))))),⟨⟨⟨rfl,P47.sp,?_,?_⟩,P47.fp⟩,P47.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact P47.rights
  · exact P47.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have mem : s43.mem.read8 = m := by rw [H43.mem];exact funext ha.2.memory
    rw [mem] at w0
    exact postHit he hit w0 w1 w2 w3

def missLog (e : Env) := [quiet e 35, quiet e 36]

def walkLogRest (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  readLog e 32 (row a i+80) :: quiet e 33 :: quiet e 34 ::
      (if parent m a i = missing then missLog e else tail)

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | 0, _ => []
  | fuel+1, i => quiet e 28 :: readLog e 29 (row a i+64) :: quiet e 30 ::
      quiet e 31 :: (if height m a i ≤ scaled m a then finishLog e a i
      else walkLogRest e m a i (walkLog e m a fuel (parent m a i)))

private theorem word (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem parentEq (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    addr (parent m a i) = -1#64 ↔ parent m a i = missing := by
  rw [← BitVec.toNat_inj,parent,word]
  rfl

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]



private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (fuel i : Nat) :=
  ∀ s, Ready e a 28 s →
    get s 1 = addr i → get s 2 = addr a.slot → get s 10 = addr (scaled m a) →
    get s 4 = addr (a.store+start) → get s 8 = addr a.shape.bytes →
    Runs e m a s (walkLog e m a fuel i)

private theorem testLastStep (p : Program) (s : State) :
    p.evalInst testLast s = (s.setPState (AddWithCarry64 (get s 1) 1#64 false).2).advancePC := by
  rfl

private theorem isPresent (x : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x 1#64 false).2 = decide (x ≠ -1#64) := by
  simp only [ConditionHolds,AddWithCarry64]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem descend {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (go : parent m a i ≠ missing → Chain e m a fuel (parent m a i))
    (bad : parent m a i = missing → ref m a = (33,none))
    (s32 : State) (H32 : Ready e a 32 s32) (ptr : get s32 5 = addr (row a i))
    (slot : get s32 10 = addr (scaled m a)) (base : get s32 4 = addr (a.store+start))
    (strideReg : get s32 8 = addr a.shape.bytes)
    (status : get s32 2 = addr a.slot) :
    Runs e m a s32 (walkLogRest e m a i (walkLog e m a fuel (parent m a i))) := by
  have fit := bounds he live
  unfold walkLogRest
  let s33 := (put s32 1 (addr (u64At m (row a i+80)))).advancePC
  obtain ⟨step32,H33⟩ := readStep ha (s := s32) H32 1 5 80 (row a i+80)
    (by decide) (by decide) rfl (by rw [ptr,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+80)+8 ≤ a.extent) hj))
  let s34 := (s33.setPState (AddWithCarry64 (addr (parent m a i)) 1#64 false).2).advancePC
  have step33 : Fragment e s33 s34 (quiet e 33) :=
    one (s := s33) (i := ⟨33,by decide⟩) ha.1 (H33.mem.symm ▸ ha.2.loaded) H33.running H33.pc
      rfl rfl (by
        change e.prog.evalInst testLast s33 = _
        rw [testLastStep]
        simp (config := {decide := true}) only [s33, getPc, getPS, getNext, getPutSame, getPutOther, s34, parent])
      (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  have H34 : Ready e a 34 s34 := H33.flags _
  have step34 : Fragment e s34 (e.prog.evalInst (.bCond .NE (-24)) s34) (quiet e 34) :=
    one (s := s34) (i := ⟨34,by decide⟩) ha.1 (H34.mem.symm ▸ ha.2.loaded) H34.running H34.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .NE (-24)) s34 =
      if parent m a i ≠ missing then s34.setPC (s34.pc+(-24)) else s34.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (parent m a i)) 1#64 false).2 then
      s34.setPC (s34.pc+(-24)) else s34.advancePC) = _
    simp only [isPresent,decide_eq_true_eq,ne_eq,parentEq]
  rw [br] at step34
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_right (fun h => h lost)] at step34
    simp only [ite_eq_left lost]
    obtain ⟨f,walk,post⟩ := err33 he ha _ H34.follow (bad lost)
    exact ⟨f,step32 _ _ (step33 _ _ (step34 _ _ (walk))),post⟩

  rw [ite_eq_left lost] at step34
  simp only [ite_eq_right lost]
  have H28 : Ready e a 28 (s34.setPC (s34.pc+(-24))) := H34.jump (-24) (by decide)
  obtain ⟨f,walk,post⟩ := go lost _ H28
      (by simp (config := {decide := true}) only [s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
      (by simp (config := {decide := true}) only [s34, s33, getPc, getPS, getNext, getPutSame, getPutOther, slot, base, strideReg, status, parent] <;> rfl)
  exact ⟨f,step32 _ _ (step33 _ _ (step34 _ _ (walk))),post⟩

private theorem inspect {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size)
    (correct : answer m a = walk m a (fuel+1) i)
    (go : ¬ height m a i ≤ scaled m a → parent m a i ≠ missing →
      Chain e m a fuel (parent m a i)) : Chain e m a (fuel+1) i := by
  intro s28 H28 idx status slot base strideReg
  have fit := bounds he live
  rw [walk] at correct
  rw [walkLog]
  let s29 := (put s28 5 (addr (row a i))).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 5 (addr (row a i))
    (by decide) (by decide) (nodeAddr) rfl (by
      change (put s28 5 (get s28 4 + get s28 1 * get s28 8)).advancePC = _
      rw [base,idx,strideReg,rowAddr])
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  let s30 := (put s29 6 (addr (u64At m (row a i+64)))).advancePC
  obtain ⟨step29,H30⟩ := readStep ha (s := s29) H29 6 5 64 (row a i+64)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s29, getPc, getPS, getNext, getPutSame, getPutOther, ← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+64)+8 ≤ a.extent) hj))
  let s31 := (s30.setPState (AddWithCarry64 (addr (height m a i)) (~~~(addr (scaled m a))) true).2).advancePC
  have step30 : Fragment e s30 s31 (quiet e 30) :=
    one (s := s30) (i := ⟨30,by decide⟩) ha.1 (H30.mem.symm ▸ ha.2.loaded) H30.running H30.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 6) (r 10)) s30 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, s31, height, slot])
      (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  have H31 : Ready e a 31 s31 := H30.flags _
  have step31 : Fragment e s31 (e.prog.evalInst (.bCond .LS 32) s31) (quiet e 31) :=
    one (s := s31) (i := ⟨31,by decide⟩) ha.1 (H31.mem.symm ▸ ha.2.loaded) H31.running H31.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .LS 32) s31 =
      if height m a i ≤ scaled m a then s31.setPC (s31.pc+32) else s31.advancePC := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr (height m a i)) (~~~(addr (scaled m a))) true).2 then
      s31.setPC (s31.pc+32) else s31.advancePC) = _
    simp only [condLS,decide_eq_true_eq,height,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (CheckpointBlock.lowLt ok),Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)] <;> rfl
  rw [br] at step31
  by_cases stop : height m a i ≤ scaled m a
  case pos =>
    rw [ite_eq_left stop] at step31
    simp only [ite_eq_left stop] at correct ⊢
    have H39 : Ready e a 39 (s31.setPC (s31.pc+32)) := H31.jump 32 (by decide)
    obtain ⟨f,walk,post⟩ := finish he ha _ H39 i live
      (by simp (config := {decide := true}) only [s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, idx, status] <;> rfl)
      (by simp (config := {decide := true}) only [s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, idx, status] <;> rfl) (by rw [success ok,correct])
    exact ⟨f,step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (walk)))),post⟩

  rw [ite_eq_right stop] at step31
  simp only [ite_eq_right stop] at correct ⊢
  obtain ⟨f,walk,post⟩ := descend he ha fuel i live (go stop)
    (fun h => by rw [success ok,correct,ite_eq_left h]) _ H31.follow
      (by simp (config := {decide := true}) only [s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s31, s30, s29, getPc, getPS, getNext, getPutSame, getPutOther, base, slot, strideReg, status] <;> rfl)
      (by simp (config := {decide := true}) only [s31,s30,s29,getPc,getPS,getNext,getPutSame,getPutOther,status])
  exact ⟨f,step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (walk)))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (fuel i : Nat) (live : i < a.size) (enough : i < fuel)
    (correct : answer m a = walk m a fuel i) :
    Chain e m a fuel i := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    apply inspect ok he ha fuel i live correct
    intro stop present
    have lt := (he.order i live).resolve_left present
    exact ih (parent m a i) (by omega) (by omega)
      (by rw [correct,walk,ite_eq_right stop,ite_eq_right present])

def scanTail (e : Env) (a : Args) (i : Nat) (rest : List Event) :=
  quiet e 8 :: quiet e 9 :: quiet e 10 ::
    readLog e 11 (row a i) :: readLog e 12 a.node :: quiet e 13 ::
    readLog e 14 (row a i+8) :: readLog e 15 (a.node+8) :: quiet e 16 :: quiet e 17 ::
    readLog e 18 (row a i+16) :: readLog e 19 (a.node+16) :: quiet e 20 :: quiet e 21 ::
    readLog e 22 (row a i+24) :: readLog e 23 (a.node+24) :: quiet e 24 :: quiet e 25 ::
    quiet e 26 :: rest

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → List Event
  | 0 => quiet e 8 :: missLog e
  | i+1 => scanTail e a i (if mask m a i = 0 then quiet e 27 :: walkLog e m a a.size i
      else scan e m a i)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.slot :: quiet e 1 :: quiet e 2 :: quiet e 3 ::
    (if high m a ≠ 0 then [quiet e 37,quiet e 38] else
     readLog e 4 (a.store+264) :: quiet e 5 :: quiet e 6 :: readLog e 7 (a.store+272) ::
       scan e m a a.size)

private theorem testEmpty (p : Program) (s : State) :
    p.evalInst empty s = if get s 11 = 0 then s.setPC (s.pc+108) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq, ne_eq]

private theorem testAgain (p : Program) (s : State) :
    p.evalInst again s = if get s 9 ≠ 0 then s.setPC (s.pc+(-72)) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq, ne_eq]

private theorem pick (p : Program) (s : State) :
    p.evalInst selectRow s = (put s 1 (get s 11)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical, State.readReg,
    State.writeReg, selectRow]
  change (put s 1 (0 ||| get s 11)).advancePC = _
  exact congrArg (fun x => (put s 1 x).advancePC) BitVec.zero_or

private def Prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  ∀ s, Ready e a 8 s → get s 11 = addr n → get s 1 = addr a.node → get s 2 = addr a.slot →
    get s 10 = addr (scaled m a) → get s 4 = addr (a.store+start) → get s 8 = addr a.shape.bytes →
    Runs e m a s (scan e m a n)

private theorem checkRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (i : Nat) (live : i < a.size)
    (yes : mask m a i = 0 → answer m a = walk m a a.size i)
    (no : mask m a i ≠ 0 → Prefix e m a i) :
    Prefix e m a (i+1) := by
  intro s8 H8 count key cp slot base strideReg
  have fit := bounds he live
  have nonzero : get s8 11 ≠ 0 := by
    rw [count,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt live (sizeBound he))]
    simp
  have step8 : Fragment e s8 s8.advancePC (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) ha.1 (H8.mem.symm ▸ ha.2.loaded) H8.running H8.pc
      rfl rfl (by change e.prog.evalInst empty s8 = _; rw [testEmpty,ite_eq_right nonzero])
      (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)
  let s9 := s8.advancePC
  have H9 : Ready e a 9 s9 := H8.follow
  have keep11 : get s9 11 = addr (i+1) := by rw [getNext,count]
  have keep1 : get s9 1 = addr a.node := by rw [getNext,key]
  have keep2 : get s9 2 = addr a.slot := by rw [getNext,cp]
  have keep10 : get s9 10 = addr (scaled m a) := by rw [getNext,slot]
  have keep4 : get s9 4 = addr (a.store+start) := by rw [getNext,base]
  have keep8 : get s9 8 = addr a.shape.bytes := by rw [getNext,strideReg]
  obtain ⟨s10,eq9⟩ : ∃ s, s = (put s9 11 (addr i)).advancePC := ⟨_,rfl⟩
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 11 (addr i)
    (by decide) (by decide) (immOp .SUB 11 11 1) rfl (by change (put s9 11 (AddWithCarry64 (get s9 11) (~~~1#64) true).1).advancePC = _; rw [subResult,keep11]; simp [addr,BitVec.ofNat_add]; apply congrArg (fun x => (put s9 11 x).advancePC); bv_omega)
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  rw [← eq9] at step9 H10
  have v10_11 : get s10 11 = addr i := by rw [eq9,getNext,getPutSame _ _ _ (by decide)]
  have v10_1 : get s10 1 = addr a.node := by rw [eq9,getNext,getPutOther _ _ _ _ (by decide),keep1]
  have v10_2 : get s10 2 = addr a.slot := by rw [eq9,getNext,getPutOther _ _ _ _ (by decide),keep2]
  have v10_10 : get s10 10 = addr (scaled m a) := by rw [eq9,getNext,getPutOther _ _ _ _ (by decide),keep10]
  have v10_4 : get s10 4 = addr (a.store+start) := by rw [eq9,getNext,getPutOther _ _ _ _ (by decide),keep4]
  have v10_8 : get s10 8 = addr a.shape.bytes := by rw [eq9,getNext,getPutOther _ _ _ _ (by decide),keep8]
  obtain ⟨s11,eq10⟩ : ∃ s, s = (put s10 5 (addr (row a i))).advancePC := ⟨_,rfl⟩
  obtain ⟨step10,H11⟩ := logicalStep ha (s := s10) H10 5 (addr (row a i))
    (by decide) (by decide) (cursor) rfl (by change (put s10 5 (get s10 4 + get s10 11 * get s10 8)).advancePC = _;rw [v10_4,v10_11,v10_8,rowAddr])
    (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) rfl rfl
  rw [← eq10] at step10 H11
  have v11_11 : get s11 11 = addr i := by rw [eq10,getNext,getPutOther _ _ _ _ (by decide),v10_11]
  have v11_1 : get s11 1 = addr a.node := by rw [eq10,getNext,getPutOther _ _ _ _ (by decide),v10_1]
  have v11_2 : get s11 2 = addr a.slot := by rw [eq10,getNext,getPutOther _ _ _ _ (by decide),v10_2]
  have v11_10 : get s11 10 = addr (scaled m a) := by rw [eq10,getNext,getPutOther _ _ _ _ (by decide),v10_10]
  have v11_4 : get s11 4 = addr (a.store+start) := by rw [eq10,getNext,getPutOther _ _ _ _ (by decide),v10_4]
  have v11_8 : get s11 8 = addr a.shape.bytes := by rw [eq10,getNext,getPutOther _ _ _ _ (by decide),v10_8]
  have v11_5 : get s11 5 = addr (row a i) := by rw [eq10,getNext,getPutSame _ _ _ (by decide)]
  obtain ⟨s12,eq11⟩ : ∃ s, s = (put s11 9 (addr (u64At m (row a i+0)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step11,H12⟩ := readStep ha (s := s11) H11 9 5 0 (row a i+0)
    (by decide) (by decide) rfl (by rw [v11_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+0)+8 ≤ a.extent) hj))
  rw [← eq11] at step11 H12
  have v12_9 : get s12 9 = addr (u64At m (row a i+0)) := by rw [eq11,getNext,getPutSame _ _ _ (by decide)]
  have v12_11 : get s12 11 = addr i := by rw [eq11,getNext,getPutOther _ _ _ _ (by decide),v11_11]
  have v12_1 : get s12 1 = addr a.node := by rw [eq11,getNext,getPutOther _ _ _ _ (by decide),v11_1]
  have v12_2 : get s12 2 = addr a.slot := by rw [eq11,getNext,getPutOther _ _ _ _ (by decide),v11_2]
  have v12_10 : get s12 10 = addr (scaled m a) := by rw [eq11,getNext,getPutOther _ _ _ _ (by decide),v11_10]
  have v12_4 : get s12 4 = addr (a.store+start) := by rw [eq11,getNext,getPutOther _ _ _ _ (by decide),v11_4]
  have v12_8 : get s12 8 = addr a.shape.bytes := by rw [eq11,getNext,getPutOther _ _ _ _ (by decide),v11_8]
  have v12_5 : get s12 5 = addr (row a i) := by rw [eq11,getNext,getPutOther _ _ _ _ (by decide),v11_5]
  obtain ⟨s13,eq12⟩ : ∃ s, s = (put s12 6 (addr (u64At m (a.node+0)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step12,H13⟩ := readStep ha (s := s12) H12 6 1 0 (a.node+0)
    (by decide) (by decide) rfl (by rw [v12_1,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 0+8 ≤ 32) hj)))
  rw [← eq12] at step12 H13
  have v13_6 : get s13 6 = addr (u64At m (a.node+0)) := by rw [eq12,getNext,getPutSame _ _ _ (by decide)]
  have v13_9 : get s13 9 = addr (u64At m (row a i+0)) := by rw [eq12,getNext,getPutOther _ _ _ _ (by decide),v12_9]
  have v13_11 : get s13 11 = addr i := by rw [eq12,getNext,getPutOther _ _ _ _ (by decide),v12_11]
  have v13_1 : get s13 1 = addr a.node := by rw [eq12,getNext,getPutOther _ _ _ _ (by decide),v12_1]
  have v13_2 : get s13 2 = addr a.slot := by rw [eq12,getNext,getPutOther _ _ _ _ (by decide),v12_2]
  have v13_10 : get s13 10 = addr (scaled m a) := by rw [eq12,getNext,getPutOther _ _ _ _ (by decide),v12_10]
  have v13_4 : get s13 4 = addr (a.store+start) := by rw [eq12,getNext,getPutOther _ _ _ _ (by decide),v12_4]
  have v13_8 : get s13 8 = addr a.shape.bytes := by rw [eq12,getNext,getPutOther _ _ _ _ (by decide),v12_8]
  have v13_5 : get s13 5 = addr (row a i) := by rw [eq12,getNext,getPutOther _ _ _ _ (by decide),v12_5]
  obtain ⟨s14,eq13⟩ : ∃ s, s = (put s13 9 (diff m a i 0)).advancePC := ⟨_,rfl⟩
  obtain ⟨step13,H14⟩ := logicalStep ha (s := s13) H13 9 (diff m a i 0)
    (by decide) (by decide) (xorWord 9) rfl (by rw [xorStep,v13_9,v13_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) rfl rfl
  rw [← eq13] at step13 H14
  have v14_9 : get s14 9 = diff m a i 0 := by rw [eq13,getNext,getPutSame _ _ _ (by decide)]
  have v14_11 : get s14 11 = addr i := by rw [eq13,getNext,getPutOther _ _ _ _ (by decide),v13_11]
  have v14_1 : get s14 1 = addr a.node := by rw [eq13,getNext,getPutOther _ _ _ _ (by decide),v13_1]
  have v14_2 : get s14 2 = addr a.slot := by rw [eq13,getNext,getPutOther _ _ _ _ (by decide),v13_2]
  have v14_10 : get s14 10 = addr (scaled m a) := by rw [eq13,getNext,getPutOther _ _ _ _ (by decide),v13_10]
  have v14_4 : get s14 4 = addr (a.store+start) := by rw [eq13,getNext,getPutOther _ _ _ _ (by decide),v13_4]
  have v14_8 : get s14 8 = addr a.shape.bytes := by rw [eq13,getNext,getPutOther _ _ _ _ (by decide),v13_8]
  have v14_5 : get s14 5 = addr (row a i) := by rw [eq13,getNext,getPutOther _ _ _ _ (by decide),v13_5]
  obtain ⟨s15,eq14⟩ : ∃ s, s = (put s14 7 (addr (u64At m (row a i+8)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 7 5 8 (row a i+8)
    (by decide) (by decide) rfl (by rw [v14_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+8)+8 ≤ a.extent) hj))
  rw [← eq14] at step14 H15
  have v15_7 : get s15 7 = addr (u64At m (row a i+8)) := by rw [eq14,getNext,getPutSame _ _ _ (by decide)]
  have v15_9 : get s15 9 = diff m a i 0 := by rw [eq14,getNext,getPutOther _ _ _ _ (by decide),v14_9]
  have v15_11 : get s15 11 = addr i := by rw [eq14,getNext,getPutOther _ _ _ _ (by decide),v14_11]
  have v15_1 : get s15 1 = addr a.node := by rw [eq14,getNext,getPutOther _ _ _ _ (by decide),v14_1]
  have v15_2 : get s15 2 = addr a.slot := by rw [eq14,getNext,getPutOther _ _ _ _ (by decide),v14_2]
  have v15_10 : get s15 10 = addr (scaled m a) := by rw [eq14,getNext,getPutOther _ _ _ _ (by decide),v14_10]
  have v15_4 : get s15 4 = addr (a.store+start) := by rw [eq14,getNext,getPutOther _ _ _ _ (by decide),v14_4]
  have v15_8 : get s15 8 = addr a.shape.bytes := by rw [eq14,getNext,getPutOther _ _ _ _ (by decide),v14_8]
  have v15_5 : get s15 5 = addr (row a i) := by rw [eq14,getNext,getPutOther _ _ _ _ (by decide),v14_5]
  obtain ⟨s16,eq15⟩ : ∃ s, s = (put s15 6 (addr (u64At m (a.node+8)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step15,H16⟩ := readStep ha (s := s15) H15 6 1 8 (a.node+8)
    (by decide) (by decide) rfl (by rw [v15_1,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 8+8 ≤ 32) hj)))
  rw [← eq15] at step15 H16
  have v16_6 : get s16 6 = addr (u64At m (a.node+8)) := by rw [eq15,getNext,getPutSame _ _ _ (by decide)]
  have v16_9 : get s16 9 = diff m a i 0 := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_9]
  have v16_7 : get s16 7 = addr (u64At m (row a i+8)) := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_7]
  have v16_11 : get s16 11 = addr i := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_11]
  have v16_1 : get s16 1 = addr a.node := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_1]
  have v16_2 : get s16 2 = addr a.slot := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_2]
  have v16_10 : get s16 10 = addr (scaled m a) := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_10]
  have v16_4 : get s16 4 = addr (a.store+start) := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_4]
  have v16_8 : get s16 8 = addr a.shape.bytes := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_8]
  have v16_5 : get s16 5 = addr (row a i) := by rw [eq15,getNext,getPutOther _ _ _ _ (by decide),v15_5]
  obtain ⟨s17,eq16⟩ : ∃ s, s = (put s16 7 (diff m a i 8)).advancePC := ⟨_,rfl⟩
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 7 (diff m a i 8)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v16_7,v16_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  rw [← eq16] at step16 H17
  have v17_7 : get s17 7 = diff m a i 8 := by rw [eq16,getNext,getPutSame _ _ _ (by decide)]
  have v17_9 : get s17 9 = diff m a i 0 := by rw [eq16,getNext,getPutOther _ _ _ _ (by decide),v16_9]
  have v17_11 : get s17 11 = addr i := by rw [eq16,getNext,getPutOther _ _ _ _ (by decide),v16_11]
  have v17_1 : get s17 1 = addr a.node := by rw [eq16,getNext,getPutOther _ _ _ _ (by decide),v16_1]
  have v17_2 : get s17 2 = addr a.slot := by rw [eq16,getNext,getPutOther _ _ _ _ (by decide),v16_2]
  have v17_10 : get s17 10 = addr (scaled m a) := by rw [eq16,getNext,getPutOther _ _ _ _ (by decide),v16_10]
  have v17_4 : get s17 4 = addr (a.store+start) := by rw [eq16,getNext,getPutOther _ _ _ _ (by decide),v16_4]
  have v17_8 : get s17 8 = addr a.shape.bytes := by rw [eq16,getNext,getPutOther _ _ _ _ (by decide),v16_8]
  have v17_5 : get s17 5 = addr (row a i) := by rw [eq16,getNext,getPutOther _ _ _ _ (by decide),v16_5]
  obtain ⟨s18,eq17⟩ : ∃ s, s = (put s17 9 ((diff m a i 0 ||| diff m a i 8))).advancePC := ⟨_,rfl⟩
  obtain ⟨step17,H18⟩ := logicalStep ha (s := s17) H17 9 ((diff m a i 0 ||| diff m a i 8))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v17_9,v17_7])
    (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) rfl rfl
  rw [← eq17] at step17 H18
  have v18_9 : get s18 9 = (diff m a i 0 ||| diff m a i 8) := by rw [eq17,getNext,getPutSame _ _ _ (by decide)]
  have v18_11 : get s18 11 = addr i := by rw [eq17,getNext,getPutOther _ _ _ _ (by decide),v17_11]
  have v18_1 : get s18 1 = addr a.node := by rw [eq17,getNext,getPutOther _ _ _ _ (by decide),v17_1]
  have v18_2 : get s18 2 = addr a.slot := by rw [eq17,getNext,getPutOther _ _ _ _ (by decide),v17_2]
  have v18_10 : get s18 10 = addr (scaled m a) := by rw [eq17,getNext,getPutOther _ _ _ _ (by decide),v17_10]
  have v18_4 : get s18 4 = addr (a.store+start) := by rw [eq17,getNext,getPutOther _ _ _ _ (by decide),v17_4]
  have v18_8 : get s18 8 = addr a.shape.bytes := by rw [eq17,getNext,getPutOther _ _ _ _ (by decide),v17_8]
  have v18_5 : get s18 5 = addr (row a i) := by rw [eq17,getNext,getPutOther _ _ _ _ (by decide),v17_5]
  obtain ⟨s19,eq18⟩ : ∃ s, s = (put s18 7 (addr (u64At m (row a i+16)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 7 5 16 (row a i+16)
    (by decide) (by decide) rfl (by rw [v18_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+16)+8 ≤ a.extent) hj))
  rw [← eq18] at step18 H19
  have v19_7 : get s19 7 = addr (u64At m (row a i+16)) := by rw [eq18,getNext,getPutSame _ _ _ (by decide)]
  have v19_9 : get s19 9 = (diff m a i 0 ||| diff m a i 8) := by rw [eq18,getNext,getPutOther _ _ _ _ (by decide),v18_9]
  have v19_11 : get s19 11 = addr i := by rw [eq18,getNext,getPutOther _ _ _ _ (by decide),v18_11]
  have v19_1 : get s19 1 = addr a.node := by rw [eq18,getNext,getPutOther _ _ _ _ (by decide),v18_1]
  have v19_2 : get s19 2 = addr a.slot := by rw [eq18,getNext,getPutOther _ _ _ _ (by decide),v18_2]
  have v19_10 : get s19 10 = addr (scaled m a) := by rw [eq18,getNext,getPutOther _ _ _ _ (by decide),v18_10]
  have v19_4 : get s19 4 = addr (a.store+start) := by rw [eq18,getNext,getPutOther _ _ _ _ (by decide),v18_4]
  have v19_8 : get s19 8 = addr a.shape.bytes := by rw [eq18,getNext,getPutOther _ _ _ _ (by decide),v18_8]
  have v19_5 : get s19 5 = addr (row a i) := by rw [eq18,getNext,getPutOther _ _ _ _ (by decide),v18_5]
  obtain ⟨s20,eq19⟩ : ∃ s, s = (put s19 6 (addr (u64At m (a.node+16)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step19,H20⟩ := readStep ha (s := s19) H19 6 1 16 (a.node+16)
    (by decide) (by decide) rfl (by rw [v19_1,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 16+8 ≤ 32) hj)))
  rw [← eq19] at step19 H20
  have v20_6 : get s20 6 = addr (u64At m (a.node+16)) := by rw [eq19,getNext,getPutSame _ _ _ (by decide)]
  have v20_9 : get s20 9 = (diff m a i 0 ||| diff m a i 8) := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_9]
  have v20_7 : get s20 7 = addr (u64At m (row a i+16)) := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_7]
  have v20_11 : get s20 11 = addr i := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_11]
  have v20_1 : get s20 1 = addr a.node := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_1]
  have v20_2 : get s20 2 = addr a.slot := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_2]
  have v20_10 : get s20 10 = addr (scaled m a) := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_10]
  have v20_4 : get s20 4 = addr (a.store+start) := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_4]
  have v20_8 : get s20 8 = addr a.shape.bytes := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_8]
  have v20_5 : get s20 5 = addr (row a i) := by rw [eq19,getNext,getPutOther _ _ _ _ (by decide),v19_5]
  obtain ⟨s21,eq20⟩ : ∃ s, s = (put s20 7 (diff m a i 16)).advancePC := ⟨_,rfl⟩
  obtain ⟨step20,H21⟩ := logicalStep ha (s := s20) H20 7 (diff m a i 16)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v20_7,v20_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl
  rw [← eq20] at step20 H21
  have v21_7 : get s21 7 = diff m a i 16 := by rw [eq20,getNext,getPutSame _ _ _ (by decide)]
  have v21_9 : get s21 9 = (diff m a i 0 ||| diff m a i 8) := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_9]
  have v21_11 : get s21 11 = addr i := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_11]
  have v21_1 : get s21 1 = addr a.node := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_1]
  have v21_2 : get s21 2 = addr a.slot := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_2]
  have v21_10 : get s21 10 = addr (scaled m a) := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_10]
  have v21_4 : get s21 4 = addr (a.store+start) := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_4]
  have v21_8 : get s21 8 = addr a.shape.bytes := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_8]
  have v21_5 : get s21 5 = addr (row a i) := by rw [eq20,getNext,getPutOther _ _ _ _ (by decide),v20_5]
  obtain ⟨s22,eq21⟩ : ∃ s, s = (put s21 9 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))).advancePC := ⟨_,rfl⟩
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 9 (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v21_9,v21_7])
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  rw [← eq21] at step21 H22
  have v22_9 : get s22 9 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq21,getNext,getPutSame _ _ _ (by decide)]
  have v22_11 : get s22 11 = addr i := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_11]
  have v22_1 : get s22 1 = addr a.node := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_1]
  have v22_2 : get s22 2 = addr a.slot := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_2]
  have v22_10 : get s22 10 = addr (scaled m a) := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_10]
  have v22_4 : get s22 4 = addr (a.store+start) := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_4]
  have v22_8 : get s22 8 = addr a.shape.bytes := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_8]
  have v22_5 : get s22 5 = addr (row a i) := by rw [eq21,getNext,getPutOther _ _ _ _ (by decide),v21_5]
  obtain ⟨s23,eq22⟩ : ∃ s, s = (put s22 7 (addr (u64At m (row a i+24)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 7 5 24 (row a i+24)
    (by decide) (by decide) rfl (by rw [v22_5,← BitVec.ofNat_add])
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by omega : (offset a i+24)+8 ≤ a.extent) hj))
  rw [← eq22] at step22 H23
  have v23_7 : get s23 7 = addr (u64At m (row a i+24)) := by rw [eq22,getNext,getPutSame _ _ _ (by decide)]
  have v23_9 : get s23 9 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_9]
  have v23_11 : get s23 11 = addr i := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_11]
  have v23_1 : get s23 1 = addr a.node := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_1]
  have v23_2 : get s23 2 = addr a.slot := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_2]
  have v23_10 : get s23 10 = addr (scaled m a) := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_10]
  have v23_4 : get s23 4 = addr (a.store+start) := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_4]
  have v23_8 : get s23 8 = addr a.shape.bytes := by rw [eq22,getNext,getPutOther _ _ _ _ (by decide),v22_8]
  obtain ⟨s24,eq23⟩ : ∃ s, s = (put s23 6 (addr (u64At m (a.node+24)))).advancePC := ⟨_,rfl⟩
  obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 6 1 24 (a.node+24)
    (by decide) (by decide) rfl (by rw [v23_1,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 24+8 ≤ 32) hj)))
  rw [← eq23] at step23 H24
  have v24_6 : get s24 6 = addr (u64At m (a.node+24)) := by rw [eq23,getNext,getPutSame _ _ _ (by decide)]
  have v24_9 : get s24 9 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_9]
  have v24_7 : get s24 7 = addr (u64At m (row a i+24)) := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_7]
  have v24_11 : get s24 11 = addr i := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_11]
  have v24_1 : get s24 1 = addr a.node := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_1]
  have v24_2 : get s24 2 = addr a.slot := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_2]
  have v24_10 : get s24 10 = addr (scaled m a) := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_10]
  have v24_4 : get s24 4 = addr (a.store+start) := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_4]
  have v24_8 : get s24 8 = addr a.shape.bytes := by rw [eq23,getNext,getPutOther _ _ _ _ (by decide),v23_8]
  obtain ⟨s25,eq24⟩ : ∃ s, s = (put s24 7 (diff m a i 24)).advancePC := ⟨_,rfl⟩
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 7 (diff m a i 24)
    (by decide) (by decide) (xorWord 7) rfl (by rw [xorStep,v24_7,v24_6];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  rw [← eq24] at step24 H25
  have v25_7 : get s25 7 = diff m a i 24 := by rw [eq24,getNext,getPutSame _ _ _ (by decide)]
  have v25_9 : get s25 9 = ((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_9]
  have v25_11 : get s25 11 = addr i := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_11]
  have v25_1 : get s25 1 = addr a.node := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_1]
  have v25_2 : get s25 2 = addr a.slot := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_2]
  have v25_10 : get s25 10 = addr (scaled m a) := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_10]
  have v25_4 : get s25 4 = addr (a.store+start) := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_4]
  have v25_8 : get s25 8 = addr a.shape.bytes := by rw [eq24,getNext,getPutOther _ _ _ _ (by decide),v24_8]
  obtain ⟨s26,eq25⟩ : ∃ s, s = (put s25 9 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))).advancePC := ⟨_,rfl⟩
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 9 ((((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24))
    (by decide) (by decide) (mergeWord) rfl (by rw [mergeStep,v25_9,v25_7])
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  rw [← eq25] at step25 H26
  have v26_9 : get s26 9 = (((diff m a i 0 ||| diff m a i 8) ||| diff m a i 16) ||| diff m a i 24) := by rw [eq25,getNext,getPutSame _ _ _ (by decide)]
  have v26_11 : get s26 11 = addr i := by rw [eq25,getNext,getPutOther _ _ _ _ (by decide),v25_11]
  have v26_1 : get s26 1 = addr a.node := by rw [eq25,getNext,getPutOther _ _ _ _ (by decide),v25_1]
  have v26_2 : get s26 2 = addr a.slot := by rw [eq25,getNext,getPutOther _ _ _ _ (by decide),v25_2]
  have v26_10 : get s26 10 = addr (scaled m a) := by rw [eq25,getNext,getPutOther _ _ _ _ (by decide),v25_10]
  have v26_4 : get s26 4 = addr (a.store+start) := by rw [eq25,getNext,getPutOther _ _ _ _ (by decide),v25_4]
  have v26_8 : get s26 8 = addr a.shape.bytes := by rw [eq25,getNext,getPutOther _ _ _ _ (by decide),v25_8]

  have step26 : Fragment e s26 (e.prog.evalInst again s26) (quiet e 26) :=
    one (s := s26) (i := ⟨26,by decide⟩) ha.1 (H26.mem.symm ▸ ha.2.loaded) H26.running H26.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  have diffEq : get s26 9 = mask m a i := v26_9
  rw [testAgain,diffEq] at step26
  rw [scan]
  unfold scanTail
  by_cases matched : mask m a i = 0
  case neg =>
    rw [ite_eq_left matched] at step26
    rw [ite_eq_right matched]
    obtain ⟨f,done,post⟩ := no matched _ (H26.jump (j := 8) (-72) (by decide))
      (by rw [getPc,v26_11]) (by rw [getPc,v26_1]) (by rw [getPc,v26_2]) (by rw [getPc,v26_10]) (by rw [getPc,v26_4]) (by rw [getPc,v26_8])
    exact ⟨f,step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (done))))))))))))))))))),post⟩
  rw [ite_eq_right (fun h => h matched)] at step26
  rw [ite_eq_left matched]
  let s27 := s26.advancePC
  have H27 : Ready e a 27 s27 := H26.follow
  obtain ⟨step27,H28⟩ := logicalStep ha (s := s27) H27 1 (addr i)
    (by decide) (by decide) selectRow rfl (by rw [pick,getNext,v26_11])
    (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,done,post⟩ := loop ok he ha a.size i live live (yes matched) _ H28
    (by rw [getNext,getPutSame _ _ _ (by decide)])
    (by rw [getNext,getPutOther _ _ _ _ (by decide),getNext,v26_2])
    (by rw [getNext,getPutOther _ _ _ _ (by decide),getNext,v26_10])
    (by rw [getNext,getPutOther _ _ _ _ (by decide),getNext,v26_4])
    (by rw [getNext,getPutOther _ _ _ _ (by decide),getNext,v26_8])
  exact ⟨f,step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (done)))))))))))))))))))),post⟩


private theorem search {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ok : high m a = 0) (he : Entry m a) (ha : admitted e m a) (n : Nat) (cap : n ≤ a.size)
    (correct : lookup m a a.size = lookup m a n) : Prefix e m a n := by
  induction n with
  | zero =>
    intro s h count _ _ _ _ _
    have st : Fragment e s (s.setPC (s.pc+108)) (quiet e 8) :=
      one (s := s) (i := ⟨8,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
        rfl rfl (by change e.prog.evalInst empty s = _;rw [testEmpty,count];rfl)
        (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
    obtain ⟨f,done,post⟩ := err33 he ha _ (h.jump 108 (by decide))
      (by rw [success ok,answer,correct]; rfl)
    exact ⟨f,st _ _ done,post⟩
  | succ i ih =>
    apply checkRow ok he ha i cap
    · intro yes
      rw [answer,correct,lookup,ite_eq_left ((maskEq ..).mp yes)]
      rfl
    · intro no
      exact ih (by omega) (by rw [correct,lookup,ite_eq_right (mt (maskEq ..).mpr no)])

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.store := ha.2.argRegs 0 (by simp [argsList])
  have node : get s0 1 = addr a.node := ha.2.argRegs 1 (by simp [argsList])
  have slot : get s0 2 = addr a.slot := ha.2.argRegs 2 (by simp [argsList])
  have fit := he.room
  unfold offset start at fit

  let s1 := (put s0 9 (addr (target m a))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 9 2 0 a.slot (by decide) (by decide) rfl
    ((BitVec.add_zero _).trans slot)
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 0+8 ≤ 8) hj)))
  let s2 := (put s1 10 (addr (scaled m a))).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 10 (addr (scaled m a))
    (by decide) (by decide) (scale a.shape) rfl (by
      rw [scaleStep,amountEq]
      have eq : get s1 9 = addr (target m a) := by rw [getNext,getPutSame _ _ _ (by decide)]
      rw [eq,CheckpointBlock.scaled]
      apply congrArg (fun v => (put s1 10 v).advancePC)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,target,Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 9 (addr (high m a))).advancePC
  have hi : high m a < 2^64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (SeenSize.u64At_lt m a.slot)
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 9 (addr (high m a))
    (by decide) (by decide) (limit a.shape) rfl (by
      rw [limitStep,amountEq]
      have eq : get s2 9 = addr (target m a) := by
        simp (config := {decide := true}) only [s2,s1,getNext,getPutOther,getPutSame]
      have bits : addr (target m a) >>> ComputeStartSlotAtEpoch.shiftLimit a.preset = addr (high m a) := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hi, target, Nat.mod_eq_of_lt (SeenSize.u64At_lt m a.slot)]
        rfl
      rw [eq]; exact congrArg (fun v => (put s2 9 v).advancePC) bits)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  have step3 : Fragment e s3 (e.prog.evalInst branch s3) (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 (H3.mem.symm ▸ ha.2.loaded) H3.running H3.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  have eq : get s3 9 = 0 ↔ high m a = 0 := by
    simp (config := {decide := true}) only [s3,getNext,getPutSame]
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]; rfl
  rw [branchStep] at step3
  unfold footprint
  by_cases ok : high m a = 0
  case neg =>
    rw [ite_eq_left (mt eq.mp ok)] at step3
    rw [ite_eq_left ok]
    obtain ⟨f,done,post⟩ := err4 he ha _ (H3.jump 136 (by decide)) (overflow ok)
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ done))),post⟩
  rw [ite_eq_right (fun h => h (eq.mpr ok))] at step3
  rw [ite_eq_right (fun h => h ok)]
  let s4 := s3.advancePC
  have H4 : Ready e a 4 s4 := H3.follow
  let s5 := (put s4 4 (addr (u64At m (a.store+264)))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 4 0 264 (a.store+264)
    (by decide) (by decide) rfl (by rw [H4.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 264+8 ≤ a.extent) hj))
  let s6 := (put s5 4 (addr (a.store+start))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 4 (addr (a.store+start))
    (by decide) (by decide) (regOp .ADD (r 4) (r 0) (r 4)) rfl (by
      rw [addRegStep,H5.right]
      simp (config := {decide := true}) only [s5,getNext,getPutSame,he.blocks,BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 8 (addr a.shape.bytes)).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 8 (addr a.shape.bytes)
    (by decide) (by decide) (movZ 8 (BitVec.ofNat 16 a.shape.bytes)) rfl (by
      rw [movZStep]; cases a.shape <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl

  let s8 := (put s7 11 (addr (u64At m (a.store+272)))).advancePC
  obtain ⟨step7,H8⟩ := readStep ha (s := s7) H7 11 0 272 (a.store+272)
    (by decide) (by decide) rfl (by rw [H7.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 272+8 ≤ a.extent) hj))
  obtain ⟨f,done,post⟩ := search ok he ha a.size (Nat.le_refl _) rfl _ H8
    (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,node,he.count] <;> rfl)
    (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,node,he.count] <;> rfl)
    (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,node,he.count] <;> rfl)
    (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,node,he.count] <;> rfl)
    (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,node,he.count] <;> rfl)
    (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,slot,node,he.count] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (done)))))))),post⟩

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ d, d+8 ≤ 32 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.slot+d),8⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ d, d+8 ≤ 32 ∧ x = ⟨true,addr (a.out+d),8⟩) ∨
      (∃ d, d+8 ≤ a.extent ∧ x = ⟨false,addr (a.store+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (a.node+d),8⟩) ∨
      (∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.slot+d),8⟩)) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 32) :
    Safe e a (writeLog e i (a.out+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.extent) :
    Safe e a (readLog e i (a.store+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.node {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 32) :
    Safe e a (readLog e i (a.node+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.slot {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.slot+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)))

private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (fuel i : Nat) (live : i < a.size) :
    Safe e a (walkLog e m a fuel i) (8*fuel+10) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  induction fuel generalizing i with
  | zero => rw [walkLog]; exact nil.raise (by omega)
  | succ fuel ih =>
    have fit := bounds he live
    have tail : Safe e a (if parent m a i = missing then missLog e
        else walkLog e m a fuel (parent m a i)) (8*fuel+10) := by
      split
      · exact ((nil.skip 36).skip 35).raise (by omega)
      next h => exact ih _ (Nat.lt_trans ((he.order i live).resolve_left h) live)
    rw [walkLog]
    split
    · have hit : Safe e a (finishLog e a i) 10 := by
        simp only [finishLog,row,Nat.add_assoc]

        have writes := ((((nil.skip 48).skip 47).out 46 24 (by decide)).out 45 16 (by decide))
        have ws := ((writes.out 44 8 (by decide)).out 43 0 (by decide))
        have rs := (ws.store 42 (offset a i+24) (by omega)).store 41 (offset a i+16) (by omega)
        exact (rs.store 40 (offset a i+8) (by omega)).store 39 (offset a i) (by omega)
      rw [show row a i + 64 = a.store + (offset a i + 64) from Nat.add_assoc ..]
      exact ((((hit.skip 31).skip 30).store 29 (offset a i+64) (by omega)).skip 28).raise (by omega)
    unfold walkLogRest
    simp only [row,Nat.add_assoc]
    exact (((((((tail.skip 34).skip 33).store 32 (offset a i+80) (by omega)).skip 31).skip 30).store 29 (offset a i+64) (by omega)).skip 28).raise (by omega)


private theorem scanSafe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (n : Nat) (cap : n ≤ a.size) :
    Safe e a (scan e m a n) (19*n+8*a.size+11) := by
  induction n with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact (((nil.skip 36).skip 35).skip 8).raise (by omega)
  | succ i ih =>
    have fit := bounds he cap
    have tail : Safe e a (if mask m a i = 0 then quiet e 27 :: walkLog e m a a.size i
        else scan e m a i) (19*i+8*a.size+11) := by
      split
      · exact ((safe e m a he _ i cap).skip 27).raise (by omega)
      exact ih (by omega)
    rw [scan]
    simp only [scanTail,row,Nat.add_assoc]
    have a3 := (((tail.skip 26).skip 25).skip 24).node 23 24 (by decide)
    have a2 := (((a3.store 22 (offset a i+24) (by omega)).skip 21).skip 20).node 19 16 (by decide)
    have a1 := (((a2.store 18 (offset a i+16) (by omega)).skip 17).skip 16).node 15 8 (by decide)
    have a0 := ((a1.store 14 (offset a i+8) (by omega)).skip 13).node 12 0 (by decide)
    exact ((((a0.store 11 (offset a i) (by omega)).skip 10).skip 9).skip 8).raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have fit := he.room
  unfold offset start at fit
  have tail := scanSafe e m a he a.size (Nat.le_refl _)
  unfold stepBound footprint
  split
  · have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact ((((((nil.skip 38).skip 37).skip 3).skip 2).skip 1).slot 0 0 (by decide)).raise (by omega)
  · have w := (((tail.store 7 272 (by omega)).skip 6).skip 5).store 4 264 (by omega)
    exact ((((w.skip 3).skip 2).skip 1).slot 0 0 (by decide)).raise (by omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits hd (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.storeFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (addr_within_sub he.slotFit hd (List.mem_range.mp hj)))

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


theorem pathByWords {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hb : e₁.base = e₂.base) (hs : e₁.state.sp = e₂.state.sp)
    (st : ∀ d, d+8 ≤ a.extent → u64At m₁ (a.store+d) = u64At m₂ (a.store+d))
    (tgt : target m₁ a = target m₂ a) (nd : ∀ d, d+8 ≤ 32 → u64At m₁ (a.node+d) = u64At m₂ (a.node+d)) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have aux (fuel i : Nat) (live : i < a.size) :
      walkLog e₁ m₁ a fuel i = walkLog e₂ m₂ a fuel i := by
    induction fuel generalizing i with
    | zero => rfl
    | succ fuel ih =>
      have fit := bounds he live
      have hgt : height m₁ a i = height m₂ a i := by
        unfold height row
        rw [Nat.add_assoc]
        exact st _ (by omega)
      have par : parent m₁ a i = parent m₂ a i := by
        unfold parent row
        rw [Nat.add_assoc]
        exact st _ (by omega)
      by_cases lost : parent m₁ a i = missing
      · simp only [walkLog,walkLogRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_left lost,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]
      have step := ih _ (Nat.lt_trans ((he.order i live).resolve_left lost) live)
      simp only [walkLog,walkLogRest,← par,hgt,CheckpointBlock.scaled,tgt,ite_eq_right lost,step,missLog,finishLog,readLog,writeLog,quiet,pcAt,hb,hs]

  have scanEq (i : Nat) (live : i ≤ a.size) :
      scan e₁ m₁ a i = scan e₂ m₂ a i := by
    induction i with
    | zero => simp only [scan,missLog,quiet,pcAt,hb,hs]
    | succ i ih =>
      rw [scan,scan,maskSame he st nd i live,aux a.size i live,ih (by omega)]
      simp only [scanTail,quiet,readLog,pcAt,hb,hs]
  rw [footprint,footprint,scanEq a.size (Nat.le_refl _)]
  simp only [CheckpointBlock.high,tgt,readLog,quiet,pcAt,hb,hs] <;> rfl

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have st (d : Nat) (hd : d+8 ≤ a.extent) :
      u64At m₁ (a.store+d) = u64At m₂ (a.store+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.store+d+j) = addr (a.store+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.storeFit hd hj)
  have nd (d : Nat) (hd : d+8 ≤ 32) :
      u64At m₁ (a.node+d) = u64At m₂ (a.node+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.node+d+j) = addr (a.node+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inl (addr_within_sub he.nodeFit hd hj))
  have sl (d : Nat) (hd : d+8 ≤ 8) :
      u64At m₁ (a.slot+d) = u64At m₂ (a.slot+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.slot+d+j) = addr (a.slot+d) + addr j from BitVec.ofNat_add ..]
    exact Or.inr (Or.inr (addr_within_sub he.slotFit hd hj))
  have tgt : target m₁ a = target m₂ a := sl 0 (by decide)
  exact pathByWords he hp.1 hp.2.2.2.2.2.1 st tgt nd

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

abbrev ControlTrace := Lantern.Reference.GetCheckpointBlock.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, .gloas, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 2552, 1⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimalG).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2000038 then 248 else
  if p.toNat = 0x2000039 then 9 else
  if p.toNat = 0x2000140 then 176 else
  if p.toNat = 0x2000141 then 8 else
  if p.toNat = 0x2000148 then 1 else
  if p.toNat = 0x2000150 then 248 else
  if p.toNat = 0x2000151 then 9 else
  if 0x2000938 ≤ p.toNat ∧ p.toNat < 0x2000940 then 255 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 196 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.store)).write 1 (addr sampleArgs.node)).write 2 (addr sampleArgs.slot)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 196
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 196 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 196),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 196 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 196 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 196))]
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
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 32 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 196 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 2552) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 32) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 32 at hq
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_get_checkpoint_block

namespace Lantern.ARM64.lantern_get_checkpoint_block

abbrev machine := Lantern.Proofs.ARM64.lantern_get_checkpoint_block.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_get_checkpoint_block.stepBound

theorem equal : Lantern.Reference.GetCheckpointBlock.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_get_checkpoint_block.equal

theorem publicTrace : Lantern.Reference.GetCheckpointBlock.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_get_checkpoint_block.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.GetCheckpointBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_get_checkpoint_block.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_get_checkpoint_block.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_get_checkpoint_block.controlTrace

end Lantern.ARM64.lantern_get_checkpoint_block
