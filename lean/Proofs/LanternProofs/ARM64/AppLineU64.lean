import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppLineU64
import LanternModels.ARM64.lantern_app_line_u64Image

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppLineU64

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineU64
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 16+13*width a.num
abbrev words (_p : Preset) := lantern_app_line_u64.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op




private abbrev selectMin : Instr := .condSelect .W64 .CSEL (r 13) (r 12) (r 13) .CC
private abbrev divOp (d : Nat) : Instr := .dataProc2 .W64 .UDIV (r d) (r 9) (r 10)
private abbrev remOp : Instr := .dataProc3 .W64 .MSUB (r 15) (r 14) (r 10) (r 9)
private abbrev storeByte : Instr := .str .B8 (r 15) (.Offset (r 0) 7)
private abbrev instruction (i : Nat) : Instr := (#[
  loadOff 9 0 0,loadOff 11 1 0,movZ 10 10,movZ 12 0,
  immOp .ADD 12 12 1,divOp 9,.cbz .W64 true (r 9) (-8),
  loadOff 9 0 0,movZ 13 512,regOp .SUB (r 13) (r 13) (r 11),
  regOp .SUBS .xzr (r 12) (r 13),selectMin,regOp .ADD (r 14) (r 11) (r 13),
  publish (r 14) 1 0,regOp .ADD (r 11) (r 1) (r 11),
  divOp 14,regOp .SUBS .xzr (r 13) (r 12),.bCond .CC 20,remOp,
  immOp .ADD 15 15 48,regOp .ADD (r 0) (r 11) (r 12),storeByte,
  immOp .ADD 9 14 0,immOp .SUB 12 12 1,.cbz .W64 true (r 12) (-36),
  movZ 0 0,retInst] : Array Instr)[i]!

private theorem op (p : Preset) (i : Fin 27) : Enc p i.val (instruction i.val) := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * (words p).size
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
    (placed : e.prog.CodeLoaded s.mem) {i : Nat} {op : Instr} (enc : Enc p i op) (pc : s.pc = pcAt e i) :
    e.prog.fetchMem s.mem s.pc = some op := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i, enc.1⟩]
  have ix : i < (words p).size := enc.1
  simpa only [getElem!_pos (words p) i ix] using enc.2

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl



private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (loadOff dst base off) s =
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
  have hsize : e.prog.code.length = 4 * (words p).size := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * (words p).size := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Nat} {op : Instr}
    {p : Preset} (hi : Image e p) (enc : Enc p i op) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i) (noRet : isReturn op = false)
    (noCall : isCall op = false)
    (step : e.prog.evalInst op s = t)
    (observed : event op s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc enc hp) noRet noCall
  rw [step, show e.mkEvent op s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩



def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    Post m a (get f 0).toNat f.mem.read8

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩


private theorem storeStep (p : Program) (s : State) (src : Reg) (base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (publish src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (s.readReg64 src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  <;> rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k : Nat) (src : Reg) (base off p n : Nat) (pc : b.pc = pcAt e k)
    (op : Enc a.preset k (publish src base (addr off))) (ptr : get b base + addr off = addr p)
    (value : b.readReg64 src = addr n) (bound : n < 2^64) (hf : Fits p 8)
    (perm : ∀ q, Writable a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let c := (b.setMem (b.mem.write64 (addr p) (addr n))).advancePC
    Fragment e b c (writeLog e k p) ∧ e.prog.CodeLoaded c.mem ∧ Write b.mem.read8 p n c.mem.read8 := by
  intro c
  have store : e.prog.evalInst (publish src base (addr off)) b = c := by
    have hc : b.mem.canWrite (get b base + addr off) 8 = true := by
      rw [ptr]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => perm _
        (allow _ (addr_within_sub hf (by decide : 0 + 8 ≤ 8) hj)))
    rw [storeStep _ _ _ _ _ hc,ptr,value]
  refine ⟨?_,codeAfterStore ha.1 hf _ (fun q h => ha.2.dataApart q (allow q h)) loaded,?_,?_⟩
  · apply one ha.1 op loaded run pc
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · exact ⟨bound,(readLE_write64 b.mem p (addr n) hf).trans (Nat.mod_eq_of_lt bound)⟩
  · exact read8_write64_outside _ _ hf _



private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {c : State} {k : Nat} (run : c.status = .Running)
    (pc : c.pc = pcAt e k) (loaded2 : e.prog.CodeLoaded c.mem)
    (sp : c.sp = e.state.sp) (fp : floatingState c = floatingState e.state)
    (saved0 : ∀ j, 18 ≤ j → j ≤ 30 → get c j = get e.state j) (status : BitVec 16)
    (enc : Enc a.preset k (movZ 0 status)) (lastOp : Enc a.preset (k+1) retInst)
    (ok : Post m a (status.zeroExtend 64).toNat c.mem.read8) :
    Runs e m a c [quiet e k,quiet e (k+1)] := by
  let d := (put c 0 (status.zeroExtend 64)).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (k+1) := advancePcAt (s := put c 0 (status.zeroExtend 64)) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact saved0 k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) ha.1 loaded2 lastOp pd
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) run
    fetched (by rfl) (by rw [last]; exact run)
  have obs : e.mkEvent retInst d = quiet e (k+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e k) :=
    one (s := c) ha.1 enc loaded2 run pc rfl rfl
      (movZStep e.prog c 0 status) (Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨rfl,sp,?_,?_⟩,fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
private theorem loadWord {e : Env} {a : Args} {s : State} {d b i off p v : Nat}
    (hi : Image e a.preset) (loaded : e.prog.CodeLoaded s.mem) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (pc : s.pc = pcAt e i)
    (op : Enc a.preset i (loadOff d b (addr off))) (loc : get s b + addr off = addr p)
    (read : s.mem.canRead (addr p) 8 = true) (val : u64At s.mem.read8 p = v) :
    Fragment e s (put s d (addr v)).advancePC (readLog e i p) := by
  have word : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetBalanceAfterWithdrawals.u64At_lt _ _)]
  apply one hi op loaded run pc rfl rfl
  · rw [loadField _ _ _ _ _ (loc.symm ▸ read),loc,word]
  · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

private theorem stepPtr (p : Program) (s : State) (d b : Nat) (n : BitVec 12) :
    p.evalInst (immOp .ADD d b n) s = (put s d (get s b + n.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    addWithCarry64_false_res] <;> rfl

private theorem predStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 12 12 1) s = (put s 12 (get s 12 - 1)).advancePC := by
  change (put s 12 (AddWithCarry64 (get s 12) (~~~1) true).1).advancePC = _
  rw [subResult]




private theorem regPC (s : State) (p : BitVec 64) (i : Nat) : get (s.setPC p) i = get s i := rfl

private theorem memGet (s : State) (v : Arm64.Memory) (k : Nat) : get (s.setMem v) k = get s k := rfl

private theorem permission {b : Arm64.Memory} {a : Args} (p v : BitVec 64)
    (read : ∀ q, Readable a q → b.canRead q 1 = true)
    (write : ∀ q, Writable a q → b.canWrite q 1 = true) :
    (∀ q, Readable a q → (b.write64 p v).canRead q 1 = true) ∧
    (∀ q, Writable a q → (b.write64 p v).canWrite q 1 = true) := by
  constructor
  · intro q hq
    have hp := read q hq
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] at hp ⊢
    exact ⟨hp.1,isLazyFree_write64_false _ _ _ _ hp.2⟩
  · intro q hq
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using write q hq


private theorem codeAfterByte {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 1) (v : BitVec 8) (apart : ∀ p, Within out 1 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write8 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * (words p).size := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 1 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * (words p).size := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write8_ne _ v (by intro eq;apply hout;rw [eq];exact inRange (b:=out) (n:=1) (i:=0) hf (by decide))]
  · rwa [perm_write8]
  · exact isLazyFree_write8_false _ _ _ _ hl

private theorem bytePerm {b : Arm64.Memory} {a : Args} (p : BitVec 64) (v : BitVec 8)
    (read : ∀ q, Readable a q → b.canRead q 1 = true)
    (write : ∀ q, Writable a q → b.canWrite q 1 = true) :
    (∀ q, Readable a q → (b.write8 p v).canRead q 1 = true) ∧
    (∀ q, Writable a q → (b.write8 p v).canWrite q 1 = true) := by
  constructor
  · intro q hq
    have hp := read q hq
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write8] at hp ⊢
    exact ⟨hp.1,isLazyFree_write8_false _ _ _ _ hp.2⟩
  · intro q hq
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write8] using write q hq


private theorem byteStep (p : Program) (s : State) (v : BitVec 64)
    (h : get s 15 = v) (hc : s.mem.canWrite (get s 0 + 7) 1 = true) :
    p.evalInst storeByte s = (s.setMem (s.mem.write8 (get s 0 + 7) (v.setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 0#5) + 7#64) 1 = true at hc
  change s.readReg64 (.gpr 15#5) = _ at h
  simp [Program.evalInst,storeByte,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc,h,show s.mem.canWrite (s.readReg64 (.gpr 0#5) + 7#64) 1 = true from hc]
  <;> rfl

def octetLog (e : Env) (i : Nat) (w : Bool) (p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨w,addr p,1⟩],none⟩

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem selectStep (p : Program) (s : State) :
    p.evalInst selectMin s =
      (put s 13 (if ConditionHolds .CC s.pstate then get s 12 else get s 13)).advancePC := rfl



private theorem divStep (p : Program) (s : State) (d : Nat) :
    p.evalInst (divOp d) s = (put s d (if get s 10 == 0#64 then 0#64 else get s 9 / get s 10)).advancePC := rfl

private theorem remStep (p : Program) (s : State) :
    p.evalInst remOp s = (put s 15 (get s 9 - get s 14 * get s 10)).advancePC := rfl

private theorem divTen (v : Nat) (h : v < 2^64) : addr v / addr 10 = addr (v/10) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v/10 < 2^64)]

private theorem remainder (v : Nat) : addr v - addr (v/10) * addr 10 = addr (v%10) := by
  rw [← BitVec.ofNat_mul]
  have hv : v = v%10 + v/10*10 := by omega
  exact (congrArg (fun w => addr w - addr (v/10*10)) hv).trans (by unfold addr;rw [BitVec.ofNat_add,BitVec.add_sub_cancel])

private structure At (e : Env) (a : Args) (s : State) (k : Nat) : Prop where
  pc : s.pc = pcAt e k
  code : e.prog.CodeLoaded s.mem
  run : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k : Nat}

private theorem At.putNext (h : At e a s k) (i : Nat) (v : BitVec 64) (small : i < 18) :
    At e a (put s i v).advancePC (k+1) :=
  ⟨advancePcAt (s := put s i v) h.pc,h.code,h.run,h.sp,h.fp,fun j lo hi => by
    rw [getNext,getPutOther _ _ _ _ (apartReg lo hi small)];exact h.saved j lo hi,h.read,h.write⟩

private theorem At.jump (h : At e a s k) (j : Nat) : At e a (s.setPC (pcAt e j)) j :=
  ⟨rfl,h.code,h.run,h.sp,h.fp,fun i l u => by rw [regPC];exact h.saved i l u,h.read,h.write⟩

private theorem countdown (ha : admitted e m a) (h : At e a s k) (d to : Nat) (off : BitVec 64)
    (enc : Enc a.preset k (.cbz .W64 true (r d) off)) (dest : addr k*4+off = addr to*4)
    (q : Nat) (lim : q < 2^64) (val : get s d = addr q) :
    let j := if q = 0 then k+1 else to
    Fragment e s (s.setPC (pcAt e j)) (quiet e k) := by
  intro j
  apply one ha.1 enc h.code h.run h.pc rfl rfl
  · have test : get s d = 0 ↔ q = 0 := by
      rw [val,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim];rfl
    have taken : s.pc + off = pcAt e to := by
      rw [h.pc]
      unfold pcAt
      rw [BitVec.add_assoc,show addr (4*k) + off = addr (4*to) by
        unfold addr at *;rw [Nat.mul_comm,Nat.mul_comm 4,BitVec.ofNat_mul,BitVec.ofNat_mul];exact dest]
    have br : e.prog.evalInst (.cbz .W64 true (r d) off) s =
        (if get s d = 0 then s.advancePC else s.setPC (s.pc+off)) := by
      change _ = (if s.readReg64 (r d) = 0 then _ else _)
      simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq,ne_eq,ite_not]
    rw [br]
    simp only [test,taken,j]
    split
    · exact congrArg s.setPC (advancePcAt h.pc)
    · rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

def widthLog (e : Env) : Nat → List Event → List Event
  | 0,l => l
  | i+1,l => quiet e 4 :: quiet e 5 :: quiet e 6 :: widthLog e i l

private theorem widthLoop (ha : admitted e m a) {n v : Nat} (h : At e a s 4)
    (hv : v < 2^64) (q : get s 9 = addr v) (ten : get s 10 = 10) (cnt : get s 12 = addr n) :
    ∃ t, At e a t 7 ∧ t.mem = s.mem ∧ get t 12 = addr (n+width v) ∧
      (∀ j, j = 0 ∨ j = 1 ∨ j = 10 ∨ j = 11 → get t j = get s j) ∧
      ∀ l, Runs e m a t l → Runs e m a s (widthLog e (width v) l) := by
  suffices loop : ∀ i v n s, width v = i → v < 2^64 → At e a s 4 →
      get s 9 = addr v → get s 10 = 10 → get s 12 = addr n →
      ∃ t, At e a t 7 ∧ t.mem = s.mem ∧ get t 12 = addr (n+i) ∧
        (∀ j, j = 0 ∨ j = 1 ∨ j = 10 ∨ j = 11 → get t j = get s j) ∧
        ∀ l, Runs e m a t l → Runs e m a s (widthLog e i l) from loop _ _ _ _ rfl hv h q ten cnt
  clear h hv q ten cnt
  intro i
  induction i with
  | zero => intro v n s eq;have := positive v;omega
  | succ i ih =>
    intro v n s eq hv h q ten cnt
    let u := (put s 12 (addr (n+1))).advancePC
    have f4 : Fragment e s u (quiet e 4) := by
      apply one (op := immOp .ADD 12 12 1) ha.1 (op _ ⟨4,by decide⟩) h.code h.run h.pc rfl rfl
      · rw [stepPtr,cnt];unfold u addr;rw [BitVec.ofNat_add];rfl
      · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
    have hu : At e a u 5 := h.putNext _ _ (by decide)
    let z := (put u 9 (addr (v/10))).advancePC
    have f5 : Fragment e u z (quiet e 5) := by
      apply one (op := divOp 9) ha.1 (op _ ⟨5,by decide⟩) hu.code hu.run hu.pc rfl rfl
      · rw [divStep]
        simp (config := {decide := true}) only [z,u,getNext,getPutOther,q,ten,show (10 : BitVec 64) = addr 10 from rfl,divTen v hv]
        <;> rfl
      · exact Event.mk.injEq .. |>.mpr ⟨hu.pc,hu.sp,rfl,rfl⟩
    have hz : At e a z 6 := hu.putNext _ _ (by decide)
    have val : get z 9 = addr (v/10) := by simp (config := {decide := true}) only [z,getNext,getPutSame]
    have f6 := countdown ha hz 9 4 (-8) (op _ ⟨6,by decide⟩) (by decide) _ (by omega : v/10 < 2^64) val
    have keep (j k : Nat) (hj : j = 0 ∨ j = 1 ∨ j = 10 ∨ j = 11) :
        get (z.setPC (pcAt e k)) j = get s j := by
      rcases hj with rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) only [regPC,z,u,getNext,getPutOther]
    have cnt' (k : Nat) : get (z.setPC (pcAt e k)) 12 = addr (n+1) := by
      simp (config := {decide := true}) only [regPC,z,u,getNext,getPutOther,getPutSame]
    rw [divide] at eq
    by_cases nz : v/10 = 0
    · simp only [nz,ite_true] at eq
      have zero : i = 0 := by omega
      subst i
      rw [ite_eq_left nz] at f6
      refine ⟨_,hz.jump 7,rfl,cnt' _,fun j => keep j 7,?_⟩
      rintro l ⟨b,w,ok⟩
      exact ⟨b,f4 _ _ (f5 _ _ (f6 _ _ w)),ok⟩
    · rw [ite_eq_right nz] at eq f6
      obtain ⟨t,ht,mem,ct,rest,pre⟩ := ih (v/10) (n+1) _ (by omega) (by omega) (hz.jump 4)
        (by rw [regPC];exact val) ((keep 10 4 (by simp)).trans ten) (cnt' _)
      refine ⟨t,ht,mem,by rw [ct];congr 1;omega,fun j hj => (rest _ hj).trans (keep _ 4 hj),?_⟩
      intro l hl
      obtain ⟨b,w,ok⟩ := pre l hl
      exact ⟨b,f4 _ _ (f5 _ _ (f6 _ _ w)),ok⟩

private theorem ccAddr {b c : Nat} (hb : b < 2^64) (hc : c < 2^64) :
    ConditionHolds .CC (AddWithCarry64 (addr b) (~~~(addr c)) true).2 = decide (b < c) := by
  rw [condCC]
  simp only [BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc]

def emitLog (e : Env) (a : Args) (n : Nat) (l : List Event) :=
  if count a < n+1 then l else
    quiet e 18 :: quiet e 19 :: quiet e 20 :: octetLog e 21 true (dst a+n) :: l

def loopLog (e : Env) (a : Args) : Nat → List Event
  | 0 => [quiet e 25,quiet e 26]
  | n+1 => quiet e 15 :: quiet e 16 :: quiet e 17 :: emitLog e a n
      (quiet e 22 :: quiet e 23 :: quiet e 24 :: loopLog e a n)

private structure Row (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n v : Nat) (s : State) (k : Nat) : Prop where
  atPC : At e a s k
  number : get s 9 = addr v
  ten : get s 10 = 10
  out : get s 11 = addr (a.line+a.used)
  left : get s 12 = addr n
  size : get s 13 = addr (count a)
  done : Progress m a s.mem.read8 n

private theorem At.memNext (h : At e a s k) (buf : Arm64.Memory) (code : e.prog.CodeLoaded buf)
    (read : ∀ q, Readable a q → buf.canRead q 1 = true)
    (write : ∀ q, Writable a q → buf.canWrite q 1 = true) :
    At e a (s.setMem buf).advancePC (k+1) := by
  refine ⟨advancePcAt (s := s.setMem buf) h.pc,code,h.run,h.sp,h.fp,?_,read,write⟩
  intro j l u
  simp only [getNext,memGet,h.saved j l u]

private theorem publishDigit (he : Entry m a) (ha : admitted e m a) {n v : Nat}
    (h : Row e m a (n+1) v s 15) (pref : Prefix a (n+1) v) :
    ∃ t, At e a t 22 ∧ get t 14 = addr (v/10) ∧ get t 10 = 10 ∧
      get t 11 = addr (a.line+a.used) ∧ get t 12 = addr (n+1) ∧ get t 13 = addr (count a) ∧
      Progress m a t.mem.read8 n ∧ ∀ l, Runs e m a t l →
        Runs e m a s (quiet e 15 :: quiet e 16 :: quiet e 17 :: emitLog e a n l) := by
  let s15 := s
  have H15 := h.atPC
  have b := bounds he
  have le := pref.le
  have hv := pref.bound
  let s16 := (put s15 14 (addr (v/10))).advancePC
  have f15 : Fragment e s15 s16 (quiet e 15) := by
    apply one (op := divOp 14) ha.1 (op _ ⟨15,by decide⟩) H15.code H15.run H15.pc rfl rfl
    · rw [divStep,h.number,h.ten];change (put s 14 (addr v / addr 10)).advancePC = _;rw [divTen v hv]
    · exact Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩
  have H16 : At e a s16 16 := H15.putNext _ _ (by decide)
  let s17 := (s16.setPState (AddWithCarry64 (addr (count a)) (~~~(addr (n+1))) true).2).advancePC
  have f16 : Fragment e s16 s17 (quiet e 16) := by
    apply one (op := regOp .SUBS .xzr (r 13) (r 12)) ha.1 (op _ ⟨16,by decide⟩) H16.code H16.run H16.pc rfl rfl
    · rw [cmpStep]
      simp (config := {decide := true}) only [s17,s16,s15,h.size,h.left,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    · exact Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩
  have H17 : At e a s17 17 := by
    refine ⟨advancePcAt (s := s16.setPState _) H16.pc,H16.code,H16.run,H16.sp,H16.fp,?_,H16.read,H16.write⟩
    intro j l u
    simp only [s17,getNext,getPS,H16.saved _ l u]
  let j := if count a < n+1 then 22 else 18
  let z := s17.setPC (pcAt e j)
  have f17 : Fragment e s17 z (quiet e 17) := by
    apply one (op := .bCond .CC 20) ha.1 (op _ ⟨17,by decide⟩) H17.code H17.run H17.pc rfl rfl
    · have cc : ConditionHolds .CC s17.pstate = decide (count a < n+1) := ccAddr (by omega) (by omega)
      change (if ConditionHolds .CC s17.pstate then s17.setPC (s17.pc+20) else s17.advancePC) = _
      simp only [cc,decide_eq_true_eq,z,j]
      split
      · exact congrArg s17.setPC (pcForward H17.pc 20 (by decide))
      · exact congrArg s17.setPC (advancePcAt H17.pc)
    · exact Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩
  have Hz := H17.jump j
  have qz : get z 14 = addr (v/10) := by
    simp (config := {decide := true}) only [z,s17,s16,regPC,getNext,getPS,getPutSame]
  have keep (k : Nat) (hk : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 14) : get z k = get s k := by
    simp only [z,s17,s16,s15,regPC,getNext,getPS,getPutOther _ _ _ _ hk]
  by_cases drop : count a < n+1
  · have hz : At e a z 22 := by rw [show 22 = j by simp [j,drop]];exact Hz
    refine ⟨z,hz,qz,(keep _ (by decide)).trans h.ten,(keep _ (by decide)).trans h.out,
      (keep _ (by decide)).trans h.left,(keep _ (by decide)).trans h.size,skip h.done (by omega),?_⟩
    rintro l ⟨f,w,ok⟩
    rw [emitLog,ite_eq_left drop]
    exact ⟨f,f15 _ _ (f16 _ _ (f17 _ _ w)),ok⟩
  let s18 := z
  have H18 : At e a s18 18 := by rw [show 18 = j by simp [j,drop]];exact Hz
  let s19 := (put s18 15 (addr (v%10))).advancePC
  have f18 : Fragment e s18 s19 (quiet e 18) := by
    apply one (op := remOp) ha.1 (op _ ⟨18,by decide⟩) H18.code H18.run H18.pc rfl rfl
    · rw [remStep,show get s18 9 = addr v from (keep _ (by decide)).trans h.number,
        qz,show get s18 10 = addr 10 from (keep _ (by decide)).trans h.ten,remainder]
    · exact Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩
  have H19 : At e a s19 19 := H18.putNext _ _ (by decide)
  let s20 := (put s19 15 (addr (v%10+48))).advancePC
  have f19 : Fragment e s19 s20 (quiet e 19) := by
    apply one (op := immOp .ADD 15 15 48) ha.1 (op _ ⟨19,by decide⟩) H19.code H19.run H19.pc rfl rfl
    · rw [stepPtr,show get s19 15 = addr (v%10) by
        simp (config := {decide := true}) only [s19,getNext,getPutSame]]
      unfold s20 addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩
  have H20 : At e a s20 20 := H19.putNext _ _ (by decide)
  let s21 := (put s20 0 (addr (a.line+a.used+(n+1)))).advancePC
  have f20 : Fragment e s20 s21 (quiet e 20) := by
    apply one (op := regOp .ADD (r 0) (r 11) (r 12)) ha.1 (op _ ⟨20,by decide⟩) H20.code H20.run H20.pc rfl rfl
    · rw [addRegStep]
      simp (config := {decide := true}) only [s21,s20,s19,s18,keep _ (by decide : BitVec.ofNat 5 11 ≠ BitVec.ofNat 5 14),keep _ (by decide : BitVec.ofNat 5 12 ≠ BitVec.ofNat 5 14),h.out,h.left,← BitVec.ofNat_add,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    · exact Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩
  have H21 : At e a s21 21 := H20.putNext _ _ (by decide)
  have loc : get s21 0 + 7 = addr (dst a+n) := by
    simp (config := {decide := true}) only [s21,getNext,getPutSame]
    change addr (a.line+a.used+(n+1)) + addr 7 = _
    rw [← BitVec.ofNat_add,show a.line+a.used+(n+1)+7 = dst a+n by unfold dst;omega]
  have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) (by omega))
  let val := digit a.num n
  let buf := s21.mem.write8 (addr (dst a+n)) val
  let t := (s21.setMem buf).advancePC
  have f21 : Fragment e s21 t (octetLog e 21 true (dst a+n)) := by
    apply one (op := storeByte) ha.1 (op _ ⟨21,by decide⟩) H21.code H21.run H21.pc rfl rfl
    · have hc : s21.mem.canWrite (get s21 0 + 7) 1 = true := by rw [loc];exact H21.write _ hw
      rw [byteStep _ _ (addr (v%10+48)) (by simp (config := {decide := true}) only [s21,s20,getNext,getPutSame,getPutOther]) hc,loc,pref.last]
    · exact Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,congrArg (fun p => [DataAccess.mk true p 1]) loc,rfl⟩
  have code : e.prog.CodeLoaded buf :=
    codeAfterByte ha.1 (by unfold Fits;omega) val (fun p h => ha.2.dataApart p
      (.inr (by unfold Within at *;omega))) H21.code
  obtain ⟨rd,wr⟩ := bytePerm (addr (dst a+n)) val H21.read H21.write
  have ht : At e a t 22 := H21.memNext buf code rd wr
  have done : Progress m a t.mem.read8 n :=
    advance he h.done (by omega) (read8_write8_eq _ _ _) (fun _ h => read8_write8_ne _ _ h)
  refine ⟨t,ht,?_,?_,?_,?_,?_,done,?_⟩
  · simp (config := {decide := true}) only [t,s21,s20,s19,s18,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    exact qz
  · simp (config := {decide := true}) only [t,s21,s20,s19,s18,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    exact (keep _ (by decide)).trans h.ten
  · simp (config := {decide := true}) only [t,s21,s20,s19,s18,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    exact (keep _ (by decide)).trans h.out
  · simp (config := {decide := true}) only [t,s21,s20,s19,s18,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    exact (keep _ (by decide)).trans h.left
  · simp (config := {decide := true}) only [t,s21,s20,s19,s18,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    exact (keep _ (by decide)).trans h.size
  rintro l ⟨f,w,ok⟩
  rw [emitLog,ite_eq_right drop]
  exact ⟨f,(f15 _ _ (f16 _ _ (f17 _ _ (f18 _ _ (f19 _ _ (f20 _ _ (f21 _ _ w))))))),ok⟩

private theorem emitLoop (he : Entry m a) (ha : admitted e m a) {n v : Nat}
    (h : Row e m a n v s 15) (pref : Prefix a n v) : Runs e m a s (loopLog e a n) := by
  induction n generalizing v s with
  | zero => have := pref.size;have := positive v;omega
  | succ n ih =>
    obtain ⟨s22,H22,num,ten,out,cnt,sz,done,pre⟩ := publishDigit he ha h pref
    have hv := pref.bound
    have := pref.le
    have := bounds he
    rw [loopLog]
    apply pre
    let s23 := (put s22 9 (addr (v/10))).advancePC
    have f22 : Fragment e s22 s23 (quiet e 22) := by
      apply one (op := immOp .ADD 9 14 0) ha.1 (op _ ⟨22,by decide⟩) H22.code H22.run H22.pc rfl rfl
      · rw [stepPtr,num,show (0 : BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]
      · exact Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩
    have H23 : At e a s23 23 := H22.putNext _ _ (by decide)
    let s24 := (put s23 12 (addr n)).advancePC
    have f23 : Fragment e s23 s24 (quiet e 23) := by
      apply one (op := immOp .SUB 12 12 1) ha.1 (op _ ⟨23,by decide⟩) H23.code H23.run H23.pc rfl rfl
      · rw [predStep,show get s23 12 = addr (n+1) by simp (config := {decide := true}) only [s23,cnt,getNext,getPutOther,getPutSame,getPS,memGet,regPC]]
        unfold s24 addr; rw [BitVec.ofNat_add];exact congrArg (fun x => (put s23 12 x).advancePC) (BitVec.add_sub_cancel _ _)
      · exact Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩
    have H24 : At e a s24 24 := H23.putNext _ _ (by decide)
    have cur : get s24 12 = addr n := by simp (config := {decide := true}) only [s24,getNext,getPutSame]
    have f24 := countdown ha H24 12 15 (-36) (op _ ⟨24,by decide⟩) (by decide) n (by omega) cur
    let j := if n = 0 then 25 else 15
    let t := s24.setPC (pcAt e j)
    have Ht : At e a t j := H24.jump _
    suffices rest : Runs e m a t (loopLog e a n) by
      obtain ⟨f,w,ok⟩ := rest
      exact ⟨f,f22 _ _ (f23 _ _ (f24 _ _ w)),ok⟩
    by_cases z : n = 0
    · rw [z] at done ⊢
      have eq : j = 25 := ite_eq_left z
      rw [eq] at Ht
      exact finish ha Ht.run Ht.pc Ht.code Ht.sp Ht.fp Ht.saved 0 (op _ ⟨25,by decide⟩)
        (op _ ⟨26,by decide⟩) (after he done)
    · have eq : j = 15 := ite_eq_right z
      rw [eq] at Ht
      apply ih _ (pref.next (by omega))
      refine ⟨Ht,?_,?_,?_,?_,?_,done⟩
      all_goals simp (config := {decide := true}) only [t,regPC,s24,s23,getNext,getPutSame,getPutOther,ten,sz,out]

def tailLog (e : Env) (a : Args) :=
  readLog e 7 a.value :: quiet e 8 :: quiet e 9 :: quiet e 10 :: quiet e 11 ::
  quiet e 12 :: writeLog e 13 a.line :: quiet e 14 :: loopLog e a (width a.num)

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.value :: readLog e 1 a.line :: quiet e 2 :: quiet e 3 ::
  widthLog e (width a.num) (tailLog e a)

private theorem numberLoad (he : Entry m a) (ha : admitted e m a) (h : At e a s k)
    (enc : Enc a.preset k (loadOff 9 0 0)) (loc : get s 0 = addr a.value) (mem : s.mem.read8 = m) :
    Fragment e s (put s 9 (addr a.num)).advancePC (readLog e k a.value) :=
  loadWord (d := 9) (b := 0) (off := 0) ha.1 h.code h.run h.sp h.pc enc
    (by rw [loc];exact BitVec.add_zero _) (canRead8_of_canRead1 _ _ (fun _ hj => h.read _
      (.inl (cwWithin he.valueFit (by decide : 0+8 ≤ 8) hj)))) (by rw [mem,he.numEq])

private theorem setup (he : Entry m a) (ha : admitted e m a) {s7 : State} (H7 : At e a s7 7)
    (mem : s7.mem.read8 = m) (src : get s7 0 = addr a.value) (line : get s7 1 = addr a.line)
    (w : get s7 12 = addr (width a.num)) (ten : get s7 10 = 10) (len : get s7 11 = addr a.used) :
    Runs e m a s7 (tailLog e a) := by
  have b := bounds he
  let s8 := (put s7 9 (addr a.num)).advancePC
  have f7 := numberLoad he ha H7 (op _ ⟨7,by decide⟩) src mem
  have H8 : At e a s8 8 := H7.putNext _ _ (by decide)
  let s9 := (put s8 13 (addr 512)).advancePC
  have f8 : Fragment e s8 s9 (quiet e 8) := by
    apply one (op := movZ 13 512) ha.1 (op _ ⟨8,by decide⟩) H8.code H8.run H8.pc rfl rfl
    · exact movZStep _ _ 13 512
    · exact Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩
  have H9 : At e a s9 9 := H8.putNext _ _ (by decide)
  let s10 := (put s9 13 (addr (512-a.used))).advancePC
  have f9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (op := regOp .SUB (r 13) (r 13) (r 11)) ha.1 (op _ ⟨9,by decide⟩) H9.code H9.run H9.pc rfl rfl
    · rw [subRegStep]
      simp (config := {decide := true}) only [s10,s9,s8,len,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
      have sub : addr 512 - addr a.used = addr (512-a.used) := by
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,Nat.sub_add_cancel he.room]
      rw [sub]
    · exact Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩
  have H10 : At e a s10 10 := H9.putNext _ _ (by decide)
  let s11 := (s10.setPState (AddWithCarry64 (addr (width a.num)) (~~~(addr (512-a.used))) true).2).advancePC
  have f10 : Fragment e s10 s11 (quiet e 10) := by
    apply one (op := regOp .SUBS .xzr (r 12) (r 13)) ha.1 (op _ ⟨10,by decide⟩) H10.code H10.run H10.pc rfl rfl
    · rw [cmpStep]
      simp (config := {decide := true}) only [s11,s10,s9,s8,w,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    · exact Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩
  have H11 : At e a s11 11 := by
    refine ⟨advancePcAt (s := s10.setPState _) H10.pc,H10.code,H10.run,H10.sp,H10.fp,?_,H10.read,H10.write⟩
    intro j l u
    simp only [s11,getNext,getPS,H10.saved _ l u]
  let s12 := (put s11 13 (addr (count a))).advancePC
  have f11 : Fragment e s11 s12 (quiet e 11) := by
    apply one (op := selectMin) ha.1 (op _ ⟨11,by decide⟩) H11.code H11.run H11.pc rfl rfl
    · have cond : ConditionHolds .CC s11.pstate = decide (width a.num < 512-a.used) :=
        ccAddr (by omega) (by omega)
      rw [selectStep]
      simp (config := {decide := true}) only [s12,s11,s10,s9,s8,w,cond,decide_eq_true_eq,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
      unfold count
      split
      · rw [Nat.min_eq_left (by omega)]
      · rw [Nat.min_eq_right (by omega)]
    · exact Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩
  have H12 : At e a s12 12 := H11.putNext _ _ (by decide)
  let s13 := (put s12 14 (addr (total a))).advancePC
  have f12 : Fragment e s12 s13 (quiet e 12) := by
    apply one (op := regOp .ADD (r 14) (r 11) (r 13)) ha.1 (op _ ⟨12,by decide⟩) H12.code H12.run H12.pc rfl rfl
    · rw [addRegStep]
      simp (config := {decide := true}) only [s13,s12,s11,s10,s9,s8,len,← BitVec.ofNat_add,total,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    · exact Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩
  have H13 : At e a s13 13 := H12.putNext _ _ (by decide)

  have dest : get s13 1 = addr a.line := by
    simp (config := {decide := true}) only [s13,s12,s11,s10,s9,s8,getNext,getPutOther,getPS,line]
  have used : get s13 11 = addr a.used := by
    simp (config := {decide := true}) only [s13,s12,s11,s10,s9,s8,getNext,getPutOther,getPS,len]
  obtain ⟨f13,code,w0⟩ := emit (b := s13) ha H13.code H13.run H13.sp 13 (r 14) 1 0 a.line (total a)
    H13.pc (op _ ⟨13,by decide⟩) (by rw [dest];exact BitVec.add_zero _)
    (by change get s13 14 = _;simp (config := {decide := true}) only [s13,getNext,getPutSame])
    (by omega) (by unfold Fits;omega) H13.write (fun _ hp => .inl hp)
  let buf := s13.mem.write64 (addr a.line) (addr (total a))
  let s14 := (s13.setMem buf).advancePC
  obtain ⟨rd,wr⟩ := permission (addr a.line) (addr (total a)) H13.read H13.write
  have H14 : At e a s14 14 := H13.memNext buf code rd wr
  let s15 := (put s14 11 (addr (a.line+a.used))).advancePC
  have f14 : Fragment e s14 s15 (quiet e 14) := by
    apply one (op := regOp .ADD (r 11) (r 1) (r 11)) ha.1 (op _ ⟨14,by decide⟩) H14.code H14.run H14.pc rfl rfl
    · rw [addRegStep]
      simp (config := {decide := true}) only [s15,s14,dest,used,← BitVec.ofNat_add,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    · exact Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩
  have H15 : At e a s15 15 := H14.putNext _ _ (by decide)
  have row : Row e m a (width a.num) a.num s15 15 := by
    have init : Write m a.line (total a) s15.mem.read8 := by rw [← mem];exact w0
    refine ⟨H15,?_,?_,?_,?_,?_,start init⟩
    all_goals simp (config := {decide := true}) only [s15,s14,s13,s12,s11,s10,s9,s8,
      memGet,getNext,getPutOther,getPS,getPutSame,w,ten]
  obtain ⟨f,wf,ok⟩ := emitLoop he ha row (first he)
  exact ⟨f,(f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ (f11 _ _ (f12 _ _ (f13 _ _ (f14 _ _ wf)))))))),ok⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩
  have src : get s0 0 = addr a.value := ha.2.argRegs 0 (by simp [argsList])
  have line : get s0 1 = addr a.line := ha.2.argRegs 1 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  let s1 := (put s0 9 (addr a.num)).advancePC
  have f0 := numberLoad he ha H0 (op _ ⟨0,by decide⟩) src mem
  have H1 : At e a s1 1 := H0.putNext _ _ (by decide)
  let s2 := (put s1 11 (addr a.used)).advancePC
  have f1 : Fragment e s1 s2 (readLog e 1 a.line) :=
    loadWord (d := 11) (b := 1) (off := 0) ha.1 H1.code H1.run H1.sp H1.pc (op _ ⟨1,by decide⟩)
      (by simp (config := {decide := true}) only [s1,getNext,getPutOther,line];exact BitVec.add_zero _)
      (canRead8_of_canRead1 _ _ (fun _ hj => H1.read _
        (.inr (cwWithin he.lineFit (by decide : 0+8 ≤ 520) hj)))) (by rw [← he.usedEq,← mem];rfl)
  have H2 : At e a s2 2 := H1.putNext _ _ (by decide)
  let s3 := (put s2 10 (addr 10)).advancePC
  have f2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (op := movZ 10 10) ha.1 (op _ ⟨2,by decide⟩) H2.code H2.run H2.pc rfl rfl
    · exact movZStep _ _ 10 10
    · exact Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩
  have H3 : At e a s3 3 := H2.putNext _ _ (by decide)
  let s4 := (put s3 12 (addr 0)).advancePC
  have f3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (op := movZ 12 0) ha.1 (op _ ⟨3,by decide⟩) H3.code H3.run H3.pc rfl rfl
    · exact movZStep _ _ 12 0
    · exact Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩
  have H4 : At e a s4 4 := H3.putNext _ _ (by decide)
  obtain ⟨t,ht,mt,wt,keep,pre⟩ := widthLoop (n := 0) ha H4 (bounds he).2.2.2.1
    (by simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutOther,getPutSame])
    (by simp (config := {decide := true}) only [s4,s3,getNext,getPutOther,getPutSame])
    (by simp (config := {decide := true}) only [s4,getNext,getPutSame])
  rw [Nat.zero_add] at wt
  have run : Runs e m a t (tailLog e a) := by
    apply setup he ha ht (by rw [mt];exact mem) _ _ wt
    all_goals rw [keep _ (by simp)]
    all_goals simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutOther,getPutSame,src,line] <;> rfl
  obtain ⟨f,w,ok⟩ := pre _ run
  exact ⟨f,f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ w))),ok⟩
private def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, Allowed a x) :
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

private theorem Safe.extendFuel {e : Env} {a : Args} {l : List Event} {fuel b : Nat}
    (h : Safe e a l fuel) (le : fuel ≤ b) : Safe e a l b :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem Safe.load {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a false (addr p)) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i [⟨false,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a true (addr p)) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i [⟨true,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ok)



private theorem Safe.byte {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (w : Bool)
    (ok : if w then Writable a (addr p) else Readable a (addr p)) :
    Safe e a (octetLog e i w p :: l) (fuel+1) := by
  apply h.add
  intro x hx
  rw [List.mem_singleton.mp hx]
  intro j hj
  change j < 1 at hj
  rw [show j = 0 by omega,show addr 0 = 0#64 from rfl,BitVec.add_zero]
  exact ok


private theorem loopSafe (e : Env) (he : Entry m a) (n : Nat) :
    Safe e a (loopLog e a n) (2+10*n) := by
  induction n with
  | zero => rw [loopLog];exact ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  | succ n ih =>
    rw [loopLog,emitLog]
    have h := ((ih.skip 24).skip 23).skip 22
    split
    · exact (((h.skip 17).skip 16).skip 15).extendFuel (by omega)
    · have := bounds he
      have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) (by omega))
      have b := (((h.byte 21 _ true hw).skip 20).skip 19).skip 18
      exact (((b.skip 17).skip 16).skip 15).extendFuel (by omega)

private theorem widthSafe {l : List Event} {fuel : Nat} (h : Safe e a l fuel) (n : Nat) :
    Safe e a (widthLog e n l) (fuel+3*n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [widthLog]
    exact (((ih.skip 6).skip 5).skip 4).extendFuel (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have num : Access a false (addr a.value) :=
    fun _ hj => .inl (cwWithin he.valueFit (by decide : 0+8 ≤ 8) hj)
  have len : Access a false (addr a.line) :=
    fun _ hj => .inr (cwWithin he.lineFit (by decide : 0+8 ≤ 520) hj)
  have store : Access a true (addr a.line) :=
    fun _ hj => .inl (cwWithin (show Fits a.line 8 by
      have := he.lineFit;unfold Fits at *;omega) (by decide : 0+8 ≤ 8) hj)
  have t := ((loopSafe e he (width a.num)).skip 14).store 13 _ store
  have u := (((((t.skip 12).skip 11).skip 10).skip 9).skip 8).load 7 _ num
  have h := (((widthSafe u (width a.num)).skip 3).skip 2).load 1 _ len
  exact (h.load 0 _ num).extendFuel (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq

  exact hs.accesses _ hx j (List.mem_range.mp hj)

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
    fun bad _ _ => (bad out.1).elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by


  have same (j : Nat) : loopLog e₁ a j = loopLog e₂ a j := by
    induction j with
    | zero => simp only [loopLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ j ih =>
      rw [loopLog,loopLog,ih]
      simp only [emitLog,octetLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  have tail : tailLog e₁ a = tailLog e₂ a := by
    simp only [tailLog,same,writeLog,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  have sameW (n : Nat) : widthLog e₁ n (tailLog e₁ a) = widthLog e₂ n (tailLog e₂ a) := by
    induction n with
    | zero => exact tail
    | succ n ih => rw [widthLog,widthLog,ih];simp only [quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,sameW,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.AppLineU64.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)


private def sampleArgs : Args := ⟨.minimal, 0x2100000, 0x2200000, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 108 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.value)).write 1 (addr sampleArgs.line)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 108
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 108 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 108),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 108 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega

    · intro q hq himg
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) ∨
        (0x2200008 ≤ q.toNat ∧ q.toNat < 0x2200009) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200208) at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) ∨
        (0x2200008 ≤ q.toNat ∧ q.toNat < 0x2200009) at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.AppLineU64
