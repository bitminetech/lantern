import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppLineHex
import LanternModels.ARM64.lantern_app_line_hexImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppLineHex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineHex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 15+14*count a
abbrev words (_p : Preset) := lantern_app_line_hex.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op



private abbrev selectMin : Instr := .condSelect .W64 .CSEL (r 9) (r 9) (r 10) .CC
private abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)

private abbrev storeByte : Instr := .str .B8 (r 12) (.Offset (r 2) 8)
private abbrev instruction (i : Nat) : Instr := (#[
  loadOff 9 1 8,loadOff 11 2 0,movZ 10 512,regOp .SUB (r 10) (r 10) (r 11),
  regOp .SUBS .xzr (r 9) (r 10),selectMin,.cbz .W64 false (r 9) 84,
  loadOff 12 1 0,regOp .ADD (r 0) (r 0) (r 12),regOp .ADD (r 10) (r 11) (r 9),
  publish (r 10) 2 0,regOp .ADD (r 2) (r 2) (r 11),movZ 13 4,
  octet 12 0,.dataProc2 .W64 .LSRV (r 12) (r 12) (r 13),.logicalImm .W64 .AND (r 12) (r 12) 15,
  immOp .ADD 14 12 39,.addSubImm .W64 .SUBS .xzr (r 12) 10 false,
  .condSelect .W64 .CSEL (r 12) (r 12) (r 14) .CC,immOp .ADD 12 12 48,storeByte,
  .logicalImm .W64 .EOR (r 13) (r 13) 4,lsr 14 13 2,regOp .ADD (r 0) (r 0) (r 14),
  immOp .ADD 2 2 1,immOp .SUB 9 9 1,
  .cbz .W64 true (r 9) (-52),movZ 0 0,retInst] : Array Instr)[i]!

private theorem op (p : Preset) (i : Fin 29) : Enc p i.val (instruction i.val) := by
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
    p.evalInst (immOp .SUB 9 9 1) s = (put s 9 (get s 9 - 1)).advancePC := by
  change (put s 9 (AddWithCarry64 (get s 9) (~~~1) true).1).advancePC = _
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


private theorem loadOctet (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base) 1 = true) :
    p.evalInst (octet dst base) s =
      (put s dst ((s.mem.read8 (get s base)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base))) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  rfl

private theorem byteStep (p : Program) (s : State) (v : BitVec 64)
    (h : get s 12 = v) (hc : s.mem.canWrite (get s 2 + 8) 1 = true) :
    p.evalInst storeByte s = (s.setMem (s.mem.write8 (get s 2 + 8) (v.setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + 8#64) 1 = true at hc
  change s.readReg64 (.gpr 12#5) = _ at h
  simp [Program.evalInst,storeByte,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc,h,show s.mem.canWrite (s.readReg64 (.gpr 2#5) + 8#64) 1 = true from hc]
  <;> rfl

def octetLog (e : Env) (i : Nat) (w : Bool) (p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨w,addr p,1⟩],none⟩

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]


private theorem variableStep (p : Program) (s : State) :
    p.evalInst (instruction 14) s =
      (put s 12 (get s 12 >>> ((get s 13).toNat % 64))).advancePC := rfl
private theorem maskStep (p : Program) (s : State) :
    p.evalInst (instruction 15) s = (put s 12 (get s 12 &&& 15)).advancePC := rfl
private theorem checkStep (p : Program) (s : State) :
    p.evalInst (instruction 17) s =
      (s.setPState (AddWithCarry64 (get s 12) (~~~10) true).2).advancePC := by
  change p.evalInst (.addSubImm .W64 .SUBS .xzr (r 12) 10 false) s = _
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl
private theorem chooseStep (p : Program) (s : State) :
    p.evalInst (instruction 18) s =
      (put s 12 (if ConditionHolds .CC s.pstate then get s 12 else get s 14)).advancePC := rfl
private theorem flipStep (p : Program) (s : State) :
    p.evalInst (instruction 21) s = (put s 13 (get s 13 ^^^ 4)).advancePC := rfl

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 27,quiet e 28]
  | n,left+1 => octetLog e 13 false (src a+n/2) ::
      quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 ::
      octetLog e 20 true (dst a+n) :: quiet e 21 :: quiet e 22 :: quiet e 23 :: quiet e 24 :: quiet e 25 :: quiet e 26 :: loopLog e a (n+1) left

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 13
  done : Progress m a s.mem.read8 n
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (src a+n/2)
  phase : get s 13 = shift n
  ptr : get s 2 = addr (a.line+a.used+n)
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private structure Copied (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 21
  done : Progress m a s.mem.read8 (n+1)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (src a+n/2)
  phase : get s 13 = shift n
  ptr : get s 2 = addr (a.line+a.used+n)
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true

private theorem copyOne {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s0 : State} {n left : Nat}
    (h0 : Ready e m a n left s0) (hi : n < count a) :
    ∃ c, Copied e m a n left c ∧ ∀ l, Runs e m a c l →
      Runs e m a s0 (octetLog e 13 false (src a+n/2) :: quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 :: octetLog e 20 true (dst a+n) :: l) := by
    have hb := bounds he
    have hr : Readable a (addr (src a+n/2)) := readAllowed he hi
    have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) hi)
    let b := s0.mem.read8 (addr (src a+n/2))
    let s1 := (put s0 12 (b.zeroExtend 64)).advancePC
    have t0 : Fragment e s0 s1 (octetLog e 13 false (src a+n/2)) := by
      apply one (s := s0) (op := octet 12 0) ha.1 (op _ ⟨13,by decide⟩) h0.code h0.running h0.pcEq rfl rfl
      · rw [loadOctet e.prog s0 12 0 (h0.source.symm ▸ h0.read _ hr),h0.source]
      · exact Event.mk.injEq .. |>.mpr ⟨h0.pcEq,h0.sp,congrArg (fun p => [DataAccess.mk false p 1])
          (show get s0 0 + 0#64 = addr (src a+n/2) by rw [BitVec.add_zero,h0.source]),rfl⟩
    have pc1 : s1.pc = pcAt e 14 := advancePcAt (s := put s0 12 _) h0.pcEq

    let x := nibble b n
    let u := if x.toNat < 10 then x else x+39
    let v := E1Hex.ascii x
    have sh : (shift n).toNat % 64 = (shift n).toNat := by unfold shift;split <;> rfl
    let aa := (put s1 12 (b.zeroExtend 64 >>> (shift n).toNat)).advancePC
    have t14 : Fragment e s1 aa (quiet e 14) := by
      apply one (s := s1) (op := instruction 14) ha.1 (op _ ⟨14,by decide⟩) h0.code h0.running pc1 rfl rfl
      · rw [variableStep,show get s1 13 = shift n by
          simp (config := {decide := true}) only [s1,getNext,getPutOther,h0.phase],sh]
        simp (config := {decide := true}) only [aa,s1,getNext,getPutSame]
      · exact Event.mk.injEq .. |>.mpr ⟨pc1,h0.sp,rfl,rfl⟩
    have pcaa : aa.pc = pcAt e 15 := advancePcAt (s := put s1 12 (b.zeroExtend 64 >>> (shift n).toNat)) pc1
    let ab := (put aa 12 x).advancePC
    have t15 : Fragment e aa ab (quiet e 15) := by
      apply one (s := aa) (op := instruction 15) ha.1 (op _ ⟨15,by decide⟩) h0.code h0.running pcaa rfl rfl
      · rw [maskStep]
        simp (config := {decide := true}) only [ab,aa,getNext,getPutSame,x,nibble]
      · exact Event.mk.injEq .. |>.mpr ⟨pcaa,h0.sp,rfl,rfl⟩
    have pcab : ab.pc = pcAt e 16 := advancePcAt (s := put aa 12 x) pcaa
    let ac := (put ab 14 (x+39)).advancePC
    have t16 : Fragment e ab ac (quiet e 16) := by
      apply one (s := ab) (op := immOp .ADD 14 12 39) ha.1 (op _ ⟨16,by decide⟩) h0.code h0.running pcab rfl rfl
      · rw [stepPtr]
        simp (config := {decide := true}) only [ac,ab,getNext,getPutSame]
        <;> rfl
      · exact Event.mk.injEq .. |>.mpr ⟨pcab,h0.sp,rfl,rfl⟩
    have pcac : ac.pc = pcAt e 17 := advancePcAt (s := put ab 14 (x+39)) pcab
    let ad := (ac.setPState (AddWithCarry64 x (~~~10) true).2).advancePC
    have t17 : Fragment e ac ad (quiet e 17) := by
      apply one (s := ac) (op := instruction 17) ha.1 (op _ ⟨17,by decide⟩) h0.code h0.running pcac rfl rfl
      · rw [checkStep]
        simp (config := {decide := true}) only [ad,ac,ab,getNext,getPutSame,getPutOther]
      · exact Event.mk.injEq .. |>.mpr ⟨pcac,h0.sp,rfl,rfl⟩
    have pcad : ad.pc = pcAt e 18 := advancePcAt (s := ac.setPState (AddWithCarry64 x (~~~10) true).2) pcac
    let ae := (put ad 12 u).advancePC
    have t18 : Fragment e ad ae (quiet e 18) := by
      apply one (s := ad) (op := instruction 18) ha.1 (op _ ⟨18,by decide⟩) h0.code h0.running pcad rfl rfl
      · have cc : ConditionHolds .CC ad.pstate = decide (x.toNat < 10) := condCC x 10
        simp only [chooseStep,cc,decide_eq_true_eq]
        simp (config := {decide := true}) only [ae,ad,ac,ab,getNext,getPS,getPutSame,getPutOther,u]
      · exact Event.mk.injEq .. |>.mpr ⟨pcad,h0.sp,rfl,rfl⟩
    have pcae : ae.pc = pcAt e 19 := advancePcAt (s := put ad 12 u) pcad
    let af := (put ae 12 v).advancePC
    have t19 : Fragment e ae af (quiet e 19) := by
      apply one (s := ae) (op := immOp .ADD 12 12 48) ha.1 (op _ ⟨19,by decide⟩) h0.code h0.running pcae rfl rfl
      · rw [stepPtr]
        simp (config := {decide := true}) only [af,ae,getNext,getPutSame]
        <;> rfl
      · exact Event.mk.injEq .. |>.mpr ⟨pcae,h0.sp,rfl,rfl⟩
    have pcaf : af.pc = pcAt e 20 := advancePcAt (s := put ae 12 v) pcae
    have loc : get af 2 + 8 = addr (dst a+n) := by
      simp (config := {decide := true}) only [af,ae,ad,ac,ab,aa,s1,getPS,getNext,getPutOther,h0.ptr]
      change addr (a.line+a.used+n) + addr 8 = _
      rw [← BitVec.ofNat_add,show a.line+a.used+n+8 = dst a+n by unfold dst;omega]
    let buf := s0.mem.write8 (addr (dst a+n)) (v.setWidth 8)
    let s2 := (af.setMem buf).advancePC
    have t1 : Fragment e af s2 (octetLog e 20 true (dst a+n)) := by
      apply one (s := af) (op := storeByte) ha.1 (op _ ⟨20,by decide⟩) h0.code h0.running pcaf rfl rfl
      · have can : af.mem.canWrite (get af 2 + 8) 1 = true := by rw [loc];exact h0.write _ hw
        rw [byteStep _ _ v (by simp (config := {decide := true}) only [af,getNext,getPutSame]) can,loc]
        rfl
      · exact Event.mk.injEq .. |>.mpr ⟨pcaf,h0.sp,congrArg (fun p => [DataAccess.mk true p 1]) loc,rfl⟩
    have code : e.prog.CodeLoaded buf :=
      codeAfterByte ha.1 (by unfold Fits;omega) (v.setWidth 8) (fun p h => ha.2.dataApart p
        (.inr (by unfold Within at *;omega))) h0.code
    have dig : v.setWidth 8 = digit b n := (digitEq b n).1
    have done : Progress m a buf.read8 (n+1) :=
      advance he h0.done hi ((read8_write8_eq _ _ _).trans dig) (fun _ h => read8_write8_ne _ _ h)
    have pc2 : s2.pc = pcAt e 21 := advancePcAt (s := af.setMem buf) pcaf

    obtain ⟨read,write⟩ := bytePerm (addr (dst a+n)) (v.setWidth 8) h0.read h0.write
    refine ⟨s2,⟨code,h0.running,pc2,done,h0.sp,h0.fp,?_,?_,?_,?_,?_,read,write⟩,?_⟩
    · simp (config := {decide := true}) only [s2,af,ae,ad,ac,ab,aa,s1,getPS,memGet,getNext,getPutOther,h0.source]
    · simp (config := {decide := true}) only [s2,af,ae,ad,ac,ab,aa,s1,getPS,memGet,getNext,getPutOther,h0.phase]
    · simp (config := {decide := true}) only [s2,af,ae,ad,ac,ab,aa,s1,getPS,memGet,getNext,getPutOther,h0.ptr]
    · simp (config := {decide := true}) only [s2,af,ae,ad,ac,ab,aa,s1,getPS,memGet,getNext,getPutOther,h0.counter]
    · intro k l u
      simp only [s2,af,ae,ad,ac,ab,aa,s1,getPS,getNext,memGet,getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 14 < 18)),h0.saved k l u]
    · rintro l ⟨z,w,post⟩
      exact ⟨z,t0 _ _ (t14 _ _ (t15 _ _ (t16 _ _ (t17 _ _ (t18 _ _ (t19 _ _ (t1 _ _ w))))))),post⟩

private structure Bumped (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 25
  done : Progress m a s.mem.read8 (n+1)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (src a+(n+1)/2)
  phase : get s 13 = shift (n+1)
  ptr : get s 2 = addr (a.line+a.used+(n+1))
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private theorem increment {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s2 : State} {n left : Nat}
    (h2 : Copied e m a n left s2) :
    ∃ c, Bumped e m a n left c ∧ ∀ l, Runs e m a c l →
      Runs e m a s2 (quiet e 21 :: quiet e 22 :: quiet e 23 :: quiet e 24 :: l) := by
    have code := h2.code
    have pc2 := h2.pcEq
    have done := h2.done
    let x1 := (put s2 13 (shift (n+1))).advancePC
    have t21 : Fragment e s2 x1 (quiet e 21) := by
      apply one (s := s2) (op := instruction 21) ha.1 (op _ ⟨21,by decide⟩) h2.code h2.running pc2 rfl rfl
      · rw [flipStep,h2.phase,toggle]
      · exact Event.mk.injEq .. |>.mpr ⟨pc2,h2.sp,rfl,rfl⟩
    have pcx1 : x1.pc = pcAt e 22 := advancePcAt (s := put s2 13 (shift (n+1))) pc2
    let x2 := (put x1 14 (shift (n+1) >>> (2:Nat))).advancePC
    have t22 : Fragment e x1 x2 (quiet e 22) := by
      apply one (s := x1) (op := lsr 14 13 2) ha.1 (op _ ⟨22,by decide⟩) h2.code h2.running pcx1 rfl rfl
      · rw [lsrStep _ _ _ _ _ (by decide)]
        rfl
      · exact Event.mk.injEq .. |>.mpr ⟨pcx1,h2.sp,rfl,rfl⟩
    have pcx2 : x2.pc = pcAt e 23 := advancePcAt (s := put x1 14 (shift (n+1) >>> (2:Nat))) pcx1
    let s3 := (put x2 0 (addr (src a+(n+1)/2))).advancePC
    have t23 : Fragment e x2 s3 (quiet e 23) := by
      apply one (s := x2) (op := regOp .ADD (r 0) (r 0) (r 14)) ha.1 (op _ ⟨23,by decide⟩) h2.code h2.running pcx2 rfl rfl
      · rw [addRegStep]
        simp (config := {decide := true}) only [s3,x2,x1,getNext,getPutSame,getPutOther,h2.source,cursor]
      · exact Event.mk.injEq .. |>.mpr ⟨pcx2,h2.sp,rfl,rfl⟩
    have pcs3 : s3.pc = pcAt e 24 := advancePcAt (s := put x2 0 (addr (src a+(n+1)/2))) pcx2
    let d := (put s3 2 (addr (a.line+a.used+(n+1)))).advancePC
    have td : Fragment e s3 d (quiet e 24) := by
      apply one (s := s3) (op := immOp .ADD 2 2 1) ha.1 (op _ ⟨24,by decide⟩) code h2.running pcs3 rfl rfl
      · rw [stepPtr,show get s3 2 = addr (a.line+a.used+n) by
          simp (config := {decide := true}) only [s3,x2,x1,getNext,getPutOther,h2.ptr],
          show (1 : BitVec 12).zeroExtend 64 = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
      · exact Event.mk.injEq .. |>.mpr ⟨pcs3,h2.sp,rfl,rfl⟩
    have pd : d.pc = pcAt e 25 := advancePcAt (s := put s3 2 _) pcs3

    refine ⟨d,⟨code,h2.running,pd,done,h2.sp,h2.fp,?_,?_,?_,?_,?_,h2.read,h2.write⟩,?_⟩
    · simp (config := {decide := true}) only [d,s3,getNext,getPutOther,getPutSame]
    · simp (config := {decide := true}) only [d,s3,x2,x1,getNext,getPutSame,getPutOther]
    · simp (config := {decide := true}) only [d,getNext,getPutSame]
    · simp (config := {decide := true}) only [d,s3,x2,x1,getNext,getPutOther,h2.counter]
    · intro j l u
      simp only [d,s3,x2,x1,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 13 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 14 < 18)),getPutOther _ _ _ _ (apartReg l u (by decide : 2 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 0 < 18)),h2.saved j l u]
    · rintro l ⟨z,w,post⟩
      exact ⟨z,t21 _ _ (t22 _ _ (t23 _ _ (td _ _ w))),post⟩


private structure Tallied (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 26
  done : Progress m a s.mem.read8 (n+1)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (src a+(n+1)/2)
  phase : get s 13 = shift (n+1)
  ptr : get s 2 = addr (a.line+a.used+(n+1))
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true



private theorem decrement {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {d : State} {n left : Nat}
    (hd : Bumped e m a n (left+1) d) :
    ∃ f, Tallied e m a n left f ∧ Fragment e d f (quiet e 25) := by
    have pd := hd.pcEq
    have code := hd.code
    have done := hd.done
    let f := (put d 9 (addr (left+1) - 1)).advancePC
    have dec := predStep e.prog d
    have eq : get d 9 = addr (left+1) := by
      simp (config := {decide := true}) only [hd.counter]
    rw [eq] at dec
    have tf : Fragment e d f (quiet e 25) :=
      one (s := d) ha.1 (op _ ⟨25,by decide⟩) code hd.running pd rfl rfl dec
        (Event.mk.injEq .. |>.mpr ⟨pd,hd.sp,rfl,rfl⟩)
    have pcf : f.pc = pcAt e 26 := advancePcAt (s := put d 9 _) pd
    have cnt : get f 9 = addr left := by
      simp only [f,getNext,getPutSame _ 9 _ (by decide),BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (addr left) 1

    refine ⟨f,⟨code,hd.running,pcf,done,hd.sp,hd.fp,?_,?_,?_,cnt,?_,hd.read,hd.write⟩,tf⟩
    · simp (config := {decide := true}) only [f,getNext,getPutOther,hd.source]
    · simp (config := {decide := true}) only [f,getNext,getPutOther,hd.phase]
    · simp (config := {decide := true}) only [f,getNext,getPutOther,hd.ptr]
    · intro j l u
      simp only [f,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18)),hd.saved j l u]

private theorem resume {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {f : State} {n j : Nat} (hf : Tallied e m a n j f)
    (p : BitVec 64) (pc : (f.setPC p).pc = pcAt e 13) :
    Ready e m a (n+1) j (f.setPC p) :=
  ⟨hf.code,hf.running,pc,hf.done,hf.sp,hf.fp,hf.source,hf.phase,hf.ptr,hf.counter,hf.saved,hf.read,hf.write⟩

private theorem repeatOrReturn {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {d : State} {n left : Nat}
    (hd : Bumped e m a n (left+1) d) (le : n+(left+1) = count a)
    (ih : ∀ j, left = j+1 → ∀ {b}, Ready e m a (n+1) (j+1) b → Runs e m a b (loopLog e a (n+1) (j+1))) :
    Runs e m a d (quiet e 25 :: quiet e 26 :: loopLog e a (n+1) left) := by
    obtain ⟨f,hf,tf⟩ := decrement ha hd
    have pcf := hf.pcEq
    have cnt := hf.counter
    have code := hf.code
    have done := hf.done
    let delta := (-52 : BitVec 64)
    let g := if addr left = 0 then f.advancePC else f.setPC (f.pc+delta)
    have br : e.prog.evalInst (.cbz .W64 true (r 9) delta) f = g := by
      change f.readReg64 (r 9) = _ at cnt
      simp [Program.evalInst,execInstWithSvc,State.readReg,cnt,g,beq_iff_eq,ne_eq,ite_not]
    have t3 : Fragment e f g (quiet e 26) :=
      one (s := f) ha.1 (op _ ⟨26,by decide⟩) code hf.running pcf rfl rfl br
        (Event.mk.injEq .. |>.mpr ⟨pcf,hf.sp,rfl,rfl⟩)

    suffices run : Runs e m a g (loopLog e a (n+1) left) by
      obtain ⟨z,w,post⟩ := run
      exact ⟨z,tf _ _ (t3 _ _ w),post⟩

    have saved := hf.saved
    cases left with
    | zero =>
      unfold g
      rw [ite_eq_left (show addr 0 = 0 from rfl),loopLog]
      have pos : f.advancePC.pc = pcAt e 27 := advancePcAt pcf
      rw [show n+1 = count a by omega] at done
      have result : Post m a 0 f.mem.read8 := after he done
      exact finish ha (c := f.advancePC) hf.running pos code hf.sp hf.fp
        (fun k l u => by rw [getNext];exact saved k l u) 0
        (op _ ⟨27,by decide⟩) (op _ ⟨28,by decide⟩) result
    | succ j =>
      have nz : addr (j+1) ≠ 0 := by
        intro eq
        have := bounds he
        have hj := congrArg BitVec.toNat eq
        change (j+1) % 2^64 = 0 at hj
        omega
      unfold g
      rw [ite_eq_right nz]
      apply ih j rfl


      exact resume hf _ (pcForward pcf delta (by decide))

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s0 : State} {n left : Nat}
    (h0 : Ready e m a n (left+1) s0) (le : n+(left+1) = count a) :
    Runs e m a s0 (loopLog e a n (left+1)) := by
  suffices step : ∀ left n s0, Ready e m a n (left+1) s0 → n+(left+1) = count a →
      (∀ j, left = j+1 → ∀ {b}, Ready e m a (n+1) (j+1) b → Runs e m a b (loopLog e a (n+1) (j+1))) →
      Runs e m a s0 (loopLog e a n (left+1)) by
    induction left generalizing s0 n with
    | zero => exact step _ _ _ h0 le (by intros;omega)
    | succ j ih =>
      apply step _ _ _ h0 le
      intro i eq b hb
      cases eq
      exact ih hb (by omega)
  clear h0 le s0 left n
  intro left n s0 h0 le ih
  have rest : Runs e m a s0 (loopLog e a n (left+1)) := by
    have hi : n < count a := by omega
    rw [loopLog]

    obtain ⟨s2,h2,stepCopy⟩ := copyOne he ha h0 hi
    apply stepCopy
    obtain ⟨d,hd,bump⟩ := increment ha h2
    apply bump
    exact repeatOrReturn he ha hd le ih
  exact rest
private theorem selectStep (p : Program) (s : State) :
    p.evalInst selectMin s =
      (put s 9 (if ConditionHolds .CC s.pstate then get s 9 else get s 10)).advancePC := rfl


def tailLog (e : Env) (a : Args) :=
  if count a = 0 then [quiet e 27,quiet e 28] else
    readLog e 7 a.slice :: quiet e 8 :: quiet e 9 :: writeLog e 10 a.line ::
    quiet e 11 :: quiet e 12 :: loopLog e a 0 (count a)

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.slice+8) :: readLog e 1 a.line :: quiet e 2 :: quiet e 3 ::
  quiet e 4 :: quiet e 5 :: quiet e 6 :: tailLog e a

private structure Sized (e : Env) (a : Args) (s : State) : Prop where
  pc : s.pc = pcAt e 7
  run : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  mem : s.mem = e.state.mem
  bytes : get s 0 = addr a.bytes
  slice : get s 1 = addr a.slice
  line : get s 2 = addr a.line
  counter : get s 9 = addr (count a)
  len : get s 11 = addr a.used
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j

private theorem nonempty {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (nz : count a ≠ 0) {s7 : State} (h : Sized e a s7) :
    Runs e m a s7 (readLog e 7 a.slice :: quiet e 8 :: quiet e 9 :: writeLog e 10 a.line ::
      quiet e 11 :: quiet e 12 :: loopLog e a 0 (count a)) := by
  have b := bounds he
  have mem : s7.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
  have loaded : e.prog.CodeLoaded s7.mem := h.mem.symm ▸ ha.2.loaded
  have read : ∀ q, Readable a q → s7.mem.canRead q 1 = true := by rw [h.mem];exact ha.2.readPerm
  have write : ∀ q, Writable a q → s7.mem.canWrite q 1 = true := by
    rw [h.mem];exact fun q hq => (ha.2.writePerm q hq).2
  let s8 := (put s7 12 (addr a.offset)).advancePC
  have t7 : Fragment e s7 s8 (readLog e 7 a.slice) :=
    loadWord (s := s7) (d := 12) (b := 1) (off := 0) ha.1 loaded h.run h.sp h.pc
      (op _ ⟨7,by decide⟩) (by rw [h.slice];exact BitVec.add_zero _)
      (canRead8_of_canRead1 _ _ (fun _ hj => read _ (.inl (cwWithin he.sliceFit (by decide : 0+8 ≤ 16) hj))))
      (by rw [mem,he.offsetEq])
  have pc8 : s8.pc = pcAt e 8 := advancePcAt (s := put s7 12 (addr a.offset)) h.pc
  let s9 := (put s8 0 (addr (src a))).advancePC
  have t8 : Fragment e s8 s9 (quiet e 8) := by
    apply one (s := s8) (op := regOp .ADD (r 0) (r 0) (r 12)) ha.1 (op _ ⟨8,by decide⟩) loaded h.run pc8 rfl rfl
    · rw [addRegStep];unfold s9
      simp (config := {decide := true}) only [s8,getNext,memGet,getPutOther,getPutSame,
        h.bytes,h.len,h.counter,h.line,← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc8,h.sp,rfl,rfl⟩
  have pc9 : s9.pc = pcAt e 9 := advancePcAt (s := put s8 0 (addr (src a))) pc8
  let s10 := (put s9 10 (addr (total a))).advancePC
  have t9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (s := s9) (op := regOp .ADD (r 10) (r 11) (r 9)) ha.1 (op _ ⟨9,by decide⟩) loaded h.run pc9 rfl rfl
    · rw [addRegStep];unfold s10
      simp (config := {decide := true}) only [s9,s8,getNext,memGet,getPutOther,getPutSame,
        h.bytes,h.len,h.counter,h.line,← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc9,h.sp,rfl,rfl⟩
  have pc10 : s10.pc = pcAt e 10 := advancePcAt (s := put s9 10 (addr (total a))) pc9

  let newmem := s7.mem.write64 (addr a.line) (addr (total a))
  let s11 := (s10.setMem newmem).advancePC
  have out : get s10 2 + addr 0 = addr a.line := by
    simp (config := {decide := true}) only [s10,s9,s8,getNext,getPutOther,h.line,← BitVec.ofNat_add]
    rfl
  have value : s10.readReg64 (r 10) = addr (total a) := by
    change get s10 10 = _
    simp (config := {decide := true}) only [s10,getNext,getPutSame]
  obtain ⟨t10,newcode,w⟩ := emit (b := s10) ha loaded h.run h.sp 10 (r 10) 2 0 a.line (total a)
    pc10 (op _ ⟨10,by decide⟩) out value (by omega) (by unfold Fits;omega) write (fun _ hp => .inl hp)
  have pc11 : s11.pc = pcAt e 11 := advancePcAt (s := s10.setMem newmem) pc10
  let s12 := (put s11 2 (addr (a.line+a.used))).advancePC
  have t11 : Fragment e s11 s12 (quiet e 11) := by
    apply one (s := s11) (op := regOp .ADD (r 2) (r 2) (r 11)) ha.1 (op _ ⟨11,by decide⟩) newcode h.run pc11 rfl rfl
    · rw [addRegStep];unfold s12
      simp (config := {decide := true}) only [s11,s10,s9,s8,getNext,memGet,getPutOther,getPutSame,
        h.bytes,h.len,h.counter,h.line,← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc11,h.sp,rfl,rfl⟩
  have pc12 : s12.pc = pcAt e 12 := advancePcAt (s := put s11 2 (addr (a.line+a.used))) pc11

  have w0 : Write m a.line (total a) newmem.read8 := by rw [← mem];exact w
  obtain ⟨rd,wr⟩ := permission (addr a.line) (addr (total a)) read write
  let s13 := (put s12 13 4).advancePC
  have t12 : Fragment e s12 s13 (quiet e 12) :=
    one (s := s12) ha.1 (op _ ⟨12,by decide⟩) newcode h.run pc12 rfl rfl
      (movZStep _ _ 13 4) (Event.mk.injEq .. |>.mpr ⟨pc12,h.sp,rfl,rfl⟩)
  have pc13 : s13.pc = pcAt e 13 := advancePcAt (s := put s12 13 4) pc12
  have ready : Ready e m a 0 (count a) s13 := by
    refine ⟨newcode,h.run,pc13,start w0,h.sp,h.fp,?_,?_,?_,?_,?_,rd,wr⟩
    · simp (config := {decide := true}) only [s13,s12,s11,s10,s9,memGet,getNext,getPutSame,getPutOther,Nat.zero_div,Nat.add_zero]
    · rfl
    · simp (config := {decide := true}) only [s13,s12,getNext,getPutSame,getPutOther,Nat.zero_div,Nat.add_zero]
    · simp (config := {decide := true}) only [s13,s12,s11,s10,s9,s8,memGet,getNext,getPutOther,h.counter]
    · intro j l u
      simp only [s13,s12,s11,s10,s9,s8,memGet,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 0 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 10 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 2 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 13 < 18)),h.saved j l u]
  obtain ⟨i,hi⟩ : ∃ i, count a = i+1 := ⟨count a-1,by omega⟩
  rw [hi] at ready ⊢
  obtain ⟨z,wf,post⟩ := loop he ha ready (by omega)
  exact ⟨z,t7 _ _ (t8 _ _ (t9 _ _ (t10 _ _ (t11 _ _ (t12 _ _ wf))))),post⟩

private theorem branch {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {v : State} (hw : v.pc = pcAt e 6)
    (run : v.status = .Running) (sp : v.sp = e.state.sp) (fp : floatingState v = floatingState e.state)
    (mem : v.mem = e.state.mem) (bytes : get v 0 = addr a.bytes) (slice : get v 1 = addr a.slice)
    (linePtr : get v 2 = addr a.line) (cnt : get v 9 = addr (count a)) (len : get v 11 = addr a.used)
    (saved : ∀ j, 18 ≤ j → j ≤ 30 → get v j = get e.state j) :
    Runs e m a v (quiet e 6 :: tailLog e a) := by
  let w := if count a = 0 then v.setPC (v.pc+84) else v.advancePC
  have loaded : e.prog.CodeLoaded v.mem := mem.symm ▸ ha.2.loaded
  have t : Fragment e v w (quiet e 6) := by
    apply one (s := v) ha.1 (op _ ⟨6,by decide⟩) loaded run hw rfl rfl
    · change e.prog.evalInst (.cbz .W64 false (r 9) 84) v = _
      have eq : addr (count a) = 0#64 ↔ count a = 0 := by
        have := bounds he
        constructor
        · intro hz
          have hh := congrArg BitVec.toNat hz
          change count a % 2^64 = 0 at hh
          omega
        · intro hz;rw [hz]
      change v.readReg64 (r 9) = _ at cnt
      simp [Program.evalInst,execInstWithSvc,State.readReg,cnt,w,beq_iff_eq,eq]
    · exact Event.mk.injEq .. |>.mpr ⟨hw,sp,rfl,rfl⟩
  suffices result : Runs e m a w (tailLog e a) by
    obtain ⟨z,walk,ok⟩ := result
    exact ⟨z,t _ _ walk,ok⟩
  unfold w tailLog
  split
  next stop =>
    have pos : (v.setPC (v.pc+84)).pc = pcAt e 27 := pcForward hw 84 (by decide)
    have done := empty he stop
    have post : Post m a 0 v.mem.read8 := by
      rw [mem,show e.state.mem.read8 = m from funext ha.2.memory]
      apply after he;rw [stop];exact done
    exact finish ha (c := v.setPC (v.pc+84)) run pos loaded sp fp
      (fun j l u => by rw [regPC];exact saved j l u) 0 (op _ ⟨27,by decide⟩) (op _ ⟨28,by decide⟩) post
  next nz =>
    exact nonempty he ha nz (s7 := v.advancePC)
      ⟨advancePcAt hw,run,sp,fp,mem,bytes,slice,linePtr,cnt,len,saved⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc

  have bytes : get s0 0 = addr a.bytes := ha.2.argRegs 0 (by simp [argsList])
  have slice : get s0 1 = addr a.slice := ha.2.argRegs 1 (by simp [argsList])
  have linePtr : get s0 2 = addr a.line := ha.2.argRegs 2 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have b := bounds he
  let s1 := (put s0 9 (addr a.size)).advancePC
  have t0 : Fragment e s0 s1 (readLog e 0 (a.slice+8)) :=
    loadWord (s := s0) (d := 9) (b := 1) (off := 8)
      ha.1 ha.2.loaded ha.2.running rfl pc0 (op _ ⟨0,by decide⟩)
      (by rw [slice,← BitVec.ofNat_add]) (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
        (.inl (cwWithin he.sliceFit (by decide : 8+8 ≤ 16) hj)))) (by rw [mem,he.sizeEq])
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 9 (addr a.size)) pc0
  let s2 := (put s1 11 (addr a.used)).advancePC
  have t1 : Fragment e s1 s2 (readLog e 1 a.line) :=
    loadWord (s := s1) (d := 11) (b := 2) (off := 0)
      ha.1 ha.2.loaded ha.2.running rfl pc1 (op _ ⟨1,by decide⟩)
      (by simp (config := {decide := true}) only [s1,getNext,getPutOther,linePtr,← BitVec.ofNat_add];rfl)
      (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
        (.inr (.inl (cwWithin he.lineFit (by decide : 0+8 ≤ 520) hj))))) (by rw [← he.usedEq,← mem];rfl)
  have pc2 : s2.pc = pcAt e 2 := advancePcAt (s := put s1 11 (addr a.used)) pc1
  let s3 := (put s2 10 (addr 512)).advancePC
  have t2 : Fragment e s2 s3 (quiet e 2) :=
    one (s := s2) ha.1 (op _ ⟨2,by decide⟩) ha.2.loaded ha.2.running pc2 rfl rfl
      (movZStep _ _ 10 512) (Event.mk.injEq .. |>.mpr ⟨pc2,rfl,rfl,rfl⟩)
  have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := put s2 10 (addr 512)) pc2
  let s4 := (put s3 10 (addr (512-a.used))).advancePC
  have t3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (s := s3) (op := regOp .SUB (r 10) (r 10) (r 11)) ha.1 (op _ ⟨3,by decide⟩)
      ha.2.loaded ha.2.running pc3 rfl rfl
    · rw [subRegStep];unfold s4
      simp (config := {decide := true}) only [s3,s2,getNext,getPutOther,getPutSame]
      have sub : addr 512 - addr a.used = addr (512-a.used) := by
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,Nat.sub_add_cancel he.room]
      rw [sub]
    · exact Event.mk.injEq .. |>.mpr ⟨pc3,rfl,rfl,rfl⟩
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := put s3 10 (addr (512-a.used))) pc3
  let s5 := (s4.setPState (AddWithCarry64 (addr a.size) (~~~(addr (512-a.used))) true).2).advancePC
  have t4 : Fragment e s4 s5 (quiet e 4) := by
    apply one (s := s4) ha.1 (op _ ⟨4,by decide⟩) ha.2.loaded ha.2.running pc4 rfl rfl
    · change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s4 = _
      rw [cmpStep];unfold s5;simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,bytes,slice,linePtr,← BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨pc4,rfl,rfl,rfl⟩
  have pc5 : s5.pc = pcAt e 5 := advancePcAt (s := s4.setPState (AddWithCarry64 (addr a.size) (~~~(addr (512-a.used))) true).2) pc4
  let s6 := (put s5 9 (addr (count a))).advancePC
  have t5 : Fragment e s5 s6 (quiet e 5) := by
    apply one (s := s5) ha.1 (op _ ⟨5,by decide⟩) ha.2.loaded ha.2.running pc5 rfl rfl
    · change e.prog.evalInst (selectMin) s5 = _
      rw [selectStep]
      have cond : ConditionHolds .CC s5.pstate = decide (a.size < (512-a.used)) := by
        change ConditionHolds .CC (AddWithCarry64 (addr a.size) (~~~(addr (512-a.used))) true).2 = _
        rw [condCC];apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.size < 2^64),Nat.mod_eq_of_lt (by omega : (512-a.used) < 2^64)]
      simp only [cond,decide_eq_true_eq]
      unfold s6
      simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,bytes,slice,linePtr,← BitVec.ofNat_add]
      unfold count
      split
      · rw [Nat.min_eq_left (by omega)]
      · rw [Nat.min_eq_right (by omega)]
    · exact Event.mk.injEq .. |>.mpr ⟨pc5,rfl,rfl,rfl⟩
  have pc6 : s6.pc = pcAt e 6 := advancePcAt (s := put s5 9 (addr (count a))) pc5

  have ready : Runs e m a s6 (quiet e 6 :: tailLog e a) := by
    apply branch (v := s6) he ha pc6 ha.2.running rfl rfl rfl
    all_goals try simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getPS,getPutOther,
      getPutSame,bytes,slice,linePtr]
    intro j l u
    simp only [getNext,getPS,getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18)),
      getPutOther _ _ _ _ (apartReg l u (by decide : 10 < 18)),
      getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18))];rfl
  obtain ⟨z,w,post⟩ := ready
  exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ (t4 _ _ (t5 _ _ w))))),post⟩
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

private theorem loopSafe (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (n left : Nat) (le : n+left = count a) :
    Safe e a (loopLog e a n left) (2+14*left) := by
  induction left generalizing n with
  | zero => rw [loopLog];exact ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  | succ j ih =>
    rw [loopLog]
    have b := bounds he
    have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) (by omega))
    have hr := readAllowed he (show n < count a by omega)
    have h := (((((((((((((ih (n+1) (by omega)).skip 26).skip 25).skip 24).skip 23).skip 22).skip 21).byte 20 _ true hw).skip 19).skip 18).skip 17).skip 16).skip 15).skip 14
    exact (h.byte 13 _ false hr).extendFuel (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have read (i : Nat) (h : i+8 ≤ 16) : Access a false (addr (a.slice+i)) :=
    fun _ hj => Or.inl (cwWithin he.sliceFit h hj)
  have len : Access a false (addr a.line) :=
    fun _ hj => Or.inr (Or.inl (cwWithin he.lineFit (by decide : 0+8 ≤ 520) hj))
  have store : Access a true (addr a.line) :=
    fun _ hj => Or.inl (cwWithin (show Fits a.line 8 by
      have := he.lineFit;unfold Fits at *;omega) (by decide : 0+8 ≤ 8) hj)
  have tail : Safe e a (tailLog e a) (8+14*count a) := by
    unfold tailLog
    split
    · exact ⟨by simp [quiet],rfl,by simp [quiet],by simp <;> omega⟩
    · have l := loopSafe e he 0 (count a) (Nat.zero_add _)
      have t := ((((l.skip 12).skip 11).store 10 _ store).skip 9).skip 8
      exact (t.load 7 _ (read 0 (by decide))).extendFuel (by omega)
  have t := ((((tail.skip 6).skip 5).skip 4).skip 3).skip 2
  exact ((t.load 1 _ len).load 0 _ (read 8 (by decide))).extendFuel (by unfold stepBound;omega)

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


  have same (n j : Nat) : loopLog e₁ a n j = loopLog e₂ a n j := by
    induction j generalizing n with
    | zero => simp only [loopLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ j ih =>
      rw [loopLog,loopLog,ih]
      simp only [octetLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,tailLog,same,writeLog,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.AppLineHex.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)


private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2100000, 0x2200000, 0, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 116 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.bytes)).write 1 (addr sampleArgs.slice)).write 2 (addr sampleArgs.line)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 116
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 116 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 116),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 116 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116))]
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega

    · intro q hq himg
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) ∨
        (0x2200008 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100010) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200208) ∨
        (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038) at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) ∨
        (0x2200008 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.AppLineHex
