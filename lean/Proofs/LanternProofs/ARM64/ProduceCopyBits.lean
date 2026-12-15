import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ProduceCopyBits
import LanternModels.ARM64.lantern_produce_copy_bitsImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.ProduceCopyBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceCopyBits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 10+16*a.size
abbrev words (_p : Preset) := lantern_produce_copy_bits.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op




private abbrev octet (dst base idx : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.RegOffset (r base) (r idx) .UXTX 0)
private abbrev storeByte : Instr := .str .B8 (r 12) (.RegOffset (r 1) (r 14) .UXTX 0)
private abbrev mask (d x n : Nat) : Instr := .logicalImm .W64 .AND (r d) (r x) (addr n)
private abbrev merge : Instr := .logicalShift .W64 .ORR (r 12) (r 12) (r 15) .LSL 0
private abbrev instruction (i : Nat) : Instr := (#[
  loadOff 9 0 136,loadOff 10 2 0,immOp .ADD 0 0 152,movZ 11 0,
  regOp .SUBS .xzr (r 11) (r 9),.bCond .CS 60,
  lsr 12 11 3,octet 12 0 12,mask 13 11 7,.dataProc2 .W64 .LSRV (r 12) (r 12) (r 13),
  mask 12 12 1,regOp .ADD (r 13) (r 10) (r 11),lsr 14 13 3,mask 13 13 7,
  .dataProc2 .W64 .LSLV (r 12) (r 12) (r 13),octet 15 1 14,merge,storeByte,
  immOp .ADD 11 11 1,.b (-60),regOp .ADD (r 10) (r 10) (r 9),publish (r 10) 2 0,
  movZ 0 0,retInst] : Array Instr)[i]!

private theorem op (p : Preset) (i : Fin 24) : Enc p i.val (instruction i.val) := by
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


private theorem loadOctet (p : Program) (s : State) (dst base idx : Nat)
    (hc : s.mem.canRead (get s base + get s idx) 1 = true) :
    p.evalInst (octet dst base idx) s =
      (put s dst ((s.mem.read8 (get s base + get s idx)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + s.readReg64 (.gpr (BitVec.ofNat 5 idx))) 1 = true at hc
  have ext (x : BitVec 64) : extendVal .W64 x .UXTX 0 = x := by simp [extendVal]
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,ext,hc,State.writeReg]
  rfl

private theorem byteStep (p : Program) (s : State) (v : BitVec 64)
    (h : get s 12 = v) (hc : s.mem.canWrite (get s 1 + get s 14) 1 = true) :
    p.evalInst storeByte s = (s.setMem (s.mem.write8 (get s 1 + get s 14) (v.setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5) + s.readReg64 (.gpr 14#5)) 1 = true at hc
  change s.readReg64 (.gpr 12#5) = _ at h
  have ext (x : BitVec 64) : extendVal .W64 x .UXTX 0 = x := by simp [extendVal]
  simp [Program.evalInst,storeByte,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,ext,hc,h,show s.mem.canWrite (s.readReg64 (.gpr 1#5) + s.readReg64 (.gpr 14#5)) 1 = true from hc]
  <;> rfl

def octetLog (e : Env) (i : Nat) (w : Bool) (p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨w,addr p,1⟩],none⟩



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

private theorem At.memNext (h : At e a s k) (buf : Arm64.Memory) (code : e.prog.CodeLoaded buf)
    (read : ∀ q, Readable a q → buf.canRead q 1 = true)
    (write : ∀ q, Writable a q → buf.canWrite q 1 = true) :
    At e a (s.setMem buf).advancePC (k+1) := by
  refine ⟨advancePcAt (s := s.setMem buf) h.pc,code,h.run,h.sp,h.fp,?_,read,write⟩
  intro j l u
  simp only [getNext,memGet,h.saved j l u]


private theorem maskStep (p : Program) (s : State) (d x n : Nat) :
    p.evalInst (mask d x n) s = (put s d (get s x &&& addr n)).advancePC := rfl
private theorem rightStep (p : Program) (s : State) :
    p.evalInst (instruction 9) s = (put s 12 (get s 12 >>> ((get s 13).toNat % 64))).advancePC := rfl
private theorem leftStep (p : Program) (s : State) :
    p.evalInst (instruction 14) s = (put s 12 (get s 12 <<< ((get s 13).toNat % 64))).advancePC := rfl
private theorem mergeStep (p : Program) (s : State) :
    p.evalInst merge s = (put s 12 (get s 12 ||| get s 15)).advancePC := by
  simp [merge,Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private structure Row (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (s : State) (k : Nat) : Prop where
  atPC : At e a s k
  source : get s 0 = addr (src a)
  dest : get s 1 = addr a.bits
  ptr : get s 2 = addr a.cursor
  size : get s 9 = addr a.size
  pos : get s 10 = addr a.pos
  ix : get s 11 = addr i
  done : Progress m a s.mem.read8 i

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 4,quiet e 5,quiet e 20,writeLog e 21 a.cursor,quiet e 22,quiet e 23]
  | i,n+1 => quiet e 4 :: quiet e 5 :: quiet e 6 :: octetLog e 7 false (src a+i/8) ::
      quiet e 8 :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 ::
      quiet e 14 :: octetLog e 15 false (target a i) :: quiet e 16 :: octetLog e 17 true (target a i) ::
      quiet e 18 :: quiet e 19 :: loopLog e a (i+1) n

def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.aggregate+136) :: readLog e 1 a.cursor :: quiet e 2 :: quiet e 3 :: loopLog e a 0 a.size

private theorem indexed {s : State} {b i : Nat} {p : BitVec 64} (h : get s b + get s i = p) :
    (evalAddrMode s (.RegOffset (r b) (r i) .UXTX 0)).1 = p := by
  have ext (x : BitVec 64) : extendVal .W64 x .UXTX 0 = x := by simp [extendVal]
  rw [← h]
  simp [evalAddrMode,ext]

private theorem body (he : Entry m a) (ha : admitted e m a) {i : Nat} {s6 : State}
    (h : Row e m a i s6 6) (hi : i < a.size) :
    ∃ t, Row e m a (i+1) t 4 ∧ ∀ l, Runs e m a t l → Runs e m a s6
      (quiet e 6 :: octetLog e 7 false (src a+i/8) ::
      quiet e 8 :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 ::
      quiet e 14 :: octetLog e 15 false (target a i) :: quiet e 16 :: octetLog e 17 true (target a i) ::
      quiet e 18 :: quiet e 19 :: l) := by
  have H6 := h.atPC
  have b := bounds he
  let x := s6.mem.read8 (addr (src a+i/8))
  let y := s6.mem.read8 (addr (target a i))
  have ix : i < 2^64 := by omega
  have dest : a.pos+i < 2^64 := by omega
  let s7 := (put s6 12 (addr ((i)/8))).advancePC
  have f6 : Fragment e s6 s7 (quiet e 6) := by
    apply one (op := lsr 12 11 3) ha.1 (op _ ⟨6,by decide⟩) H6.code H6.run H6.pc rfl rfl
    · rw [lsrStep _ _ _ _ _ (by decide)]
      change (put s6 12 (get s6 11 >>> (3 : Nat))).advancePC = _
      rw [h.ix,octetIndex ix]
    · exact Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩
  have H7 : At e a s7 7 := H6.putNext _ _ (by decide)
  have loc7 : get s7 0 + get s7 12 = addr (src a+i/8) := by
    rw [show get s7 0 = addr (src a) by simp (config := {decide := true}) only [s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],show get s7 12 = addr (i/8) by simp (config := {decide := true}) only [s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],← BitVec.ofNat_add]
  let s8 := (put s7 12 ((s7.mem.read8 (addr (src a+i/8))).zeroExtend 64)).advancePC
  have f7 : Fragment e s7 s8 (octetLog e 7 false (src a+i/8)) := by
    apply one (op := octet 12 0 12) ha.1 (op _ ⟨7,by decide⟩) H7.code H7.run H7.pc rfl rfl
    · rw [loadOctet _ _ _ _ _ (by rw [loc7];exact H7.read _ (.inl (sourceIn he hi))),loc7]
    · exact Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,congrArg (fun p => [DataAccess.mk false p 1]) (indexed loc7),rfl⟩
  have H8 : At e a s8 8 := H7.putNext _ _ (by decide)
  let s9 := (put s8 13 (addr (i%8))).advancePC
  have f8 : Fragment e s8 s9 (quiet e 8) := by
    apply one (op := mask 13 11 7) ha.1 (op _ ⟨8,by decide⟩) H8.code H8.run H8.pc rfl rfl
    · rw [maskStep,show get s8 11 = addr i by simp (config := {decide := true}) only [s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],show addr 7 = (7 : BitVec 64) from rfl,bitIndex ix]
    · exact Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩
  have H9 : At e a s9 9 := H8.putNext _ _ (by decide)
  let s10 := (put s9 12 (x.zeroExtend 64 >>> (i%8))).advancePC
  have f9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (op := instruction 9) ha.1 (op _ ⟨9,by decide⟩) H9.code H9.run H9.pc rfl rfl
    · rw [rightStep,show get s9 12 = x.zeroExtend 64 by simp (config := {decide := true}) only [s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,show get s9 13 = addr (i%8) by simp (config := {decide := true}) only [s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],indexNat]
    · exact Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩
  have H10 : At e a s10 10 := H9.putNext _ _ (by decide)
  let s11 := (put s10 12 ((x.zeroExtend 64 >>> (i%8)) &&& 1)).advancePC
  have f10 : Fragment e s10 s11 (quiet e 10) := by
    apply one (op := mask 12 12 1) ha.1 (op _ ⟨10,by decide⟩) H10.code H10.run H10.pc rfl rfl
    · rw [maskStep,show get s10 12 = x.zeroExtend 64 >>> (i%8) by simp (config := {decide := true}) only [s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩
  have H11 : At e a s11 11 := H10.putNext _ _ (by decide)
  let s12 := (put s11 13 (addr (a.pos+i))).advancePC
  have f11 : Fragment e s11 s12 (quiet e 11) := by
    apply one (op := regOp .ADD (r 13) (r 10) (r 11)) ha.1 (op _ ⟨11,by decide⟩) H11.code H11.run H11.pc rfl rfl
    · rw [addRegStep,show get s11 10 = addr a.pos by simp (config := {decide := true}) only [s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],show get s11 11 = addr i by simp (config := {decide := true}) only [s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],← BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩
  have H12 : At e a s12 12 := H11.putNext _ _ (by decide)
  let s13 := (put s12 14 (addr ((a.pos+i)/8))).advancePC
  have f12 : Fragment e s12 s13 (quiet e 12) := by
    apply one (op := lsr 14 13 3) ha.1 (op _ ⟨12,by decide⟩) H12.code H12.run H12.pc rfl rfl
    · rw [lsrStep _ _ _ _ _ (by decide)]
      change (put s12 14 (get s12 13 >>> (3 : Nat))).advancePC = _
      rw [show get s12 13 = addr (a.pos+i) by simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],octetIndex dest]
    · exact Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩
  have H13 : At e a s13 13 := H12.putNext _ _ (by decide)
  let s14 := (put s13 13 (addr ((a.pos+i)%8))).advancePC
  have f13 : Fragment e s13 s14 (quiet e 13) := by
    apply one (op := mask 13 13 7) ha.1 (op _ ⟨13,by decide⟩) H13.code H13.run H13.pc rfl rfl
    · rw [maskStep,show get s13 13 = addr (a.pos+i) by simp (config := {decide := true}) only [s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],show addr 7 = (7 : BitVec 64) from rfl,bitIndex dest]
    · exact Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩
  have H14 : At e a s14 14 := H13.putNext _ _ (by decide)
  let s15 := (put s14 12 (placedBit x a.pos i)).advancePC
  have f14 : Fragment e s14 s15 (quiet e 14) := by
    apply one (op := instruction 14) ha.1 (op _ ⟨14,by decide⟩) H14.code H14.run H14.pc rfl rfl
    · rw [leftStep,show get s14 12 = (x.zeroExtend 64 >>> (i%8)) &&& 1 by simp (config := {decide := true}) only [s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,show get s14 13 = addr ((a.pos+i)%8) by simp (config := {decide := true}) only [s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],indexNat];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩
  have H15 : At e a s15 15 := H14.putNext _ _ (by decide)
  have loc15 : get s15 1 + get s15 14 = addr (target a i) := by
    rw [show get s15 1 = addr a.bits by simp (config := {decide := true}) only [s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],show get s15 14 = addr ((a.pos+i)/8) by simp (config := {decide := true}) only [s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],← BitVec.ofNat_add];rfl
  let s16 := (put s15 15 ((s15.mem.read8 (addr (target a i))).zeroExtend 64)).advancePC
  have f15 : Fragment e s15 s16 (octetLog e 15 false (target a i)) := by
    apply one (op := octet 15 1 14) ha.1 (op _ ⟨15,by decide⟩) H15.code H15.run H15.pc rfl rfl
    · rw [loadOctet _ _ _ _ _ (by rw [loc15];exact H15.read _ (.inr (.inl (targetIn he hi)))),loc15]
    · exact Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,congrArg (fun p => [DataAccess.mk false p 1]) (indexed loc15),rfl⟩
  have H16 : At e a s16 16 := H15.putNext _ _ (by decide)
  let s17 := (put s16 12 (placedBit x a.pos i ||| y.zeroExtend 64)).advancePC
  have f16 : Fragment e s16 s17 (quiet e 16) := by
    apply one (op := merge) ha.1 (op _ ⟨16,by decide⟩) H16.code H16.run H16.pc rfl rfl
    · rw [mergeStep,show get s16 12 = placedBit x a.pos i by simp (config := {decide := true}) only [s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],show get s16 15 = y.zeroExtend 64 by simp (config := {decide := true}) only [s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl]
    · exact Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩
  have H17 : At e a s17 17 := H16.putNext _ _ (by decide)

  have loc : get s17 1 + get s17 14 = addr (target a i) := by
    rw [show get s17 1 = addr a.bits by simp (config := {decide := true}) only [s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],show get s17 14 = addr ((a.pos+i)/8) by simp (config := {decide := true}) only [s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC],← BitVec.ofNat_add];rfl
  have hw : Writable a (addr (target a i)) := .inr (targetIn he hi)
  let val := combine x y a.pos i
  let buf := s17.mem.write8 (addr (target a i)) val
  let s18 := (s17.setMem buf).advancePC
  have f17 : Fragment e s17 s18 (octetLog e 17 true (target a i)) := by
    apply one (op := storeByte) ha.1 (op _ ⟨17,by decide⟩) H17.code H17.run H17.pc rfl rfl
    · have hc : s17.mem.canWrite (get s17 1 + get s17 14) 1 = true := by rw [loc];exact H17.write _ hw
      rw [byteStep _ _ _ (show get s17 12 = placedBit x a.pos i ||| y.zeroExtend 64 by simp (config := {decide := true}) only [s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl) hc,loc,joined]
    · exact Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,congrArg (fun p => [DataAccess.mk true p 1]) (indexed loc),rfl⟩
  have code : e.prog.CodeLoaded buf :=
    codeAfterByte ha.1 (by unfold Fits target;omega) val (fun p h => ha.2.dataApart p
      (.inr (by unfold Within target at *;omega))) H17.code
  obtain ⟨rd,wr⟩ := bytePerm (addr (target a i)) val H17.read H17.write
  have H18 : At e a s18 18 := H17.memNext buf code rd wr
  have done : Progress m a buf.read8 (i+1) :=
    advance he h.done hi (read8_write8_eq _ _ _) (fun _ h => read8_write8_ne _ _ h)
  let s19 := (put s18 11 (addr (i+1))).advancePC
  have f18 : Fragment e s18 s19 (quiet e 18) := by
    apply one (op := immOp .ADD 11 11 1) ha.1 (op _ ⟨18,by decide⟩) H18.code H18.run H18.pc rfl rfl
    · rw [stepPtr,show get s18 11 = addr i by simp (config := {decide := true}) only [s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,h.ix,getNext,getPutOther,getPutSame,getPS,memGet,regPC]];unfold s19 addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩
  have H19 : At e a s19 19 := H18.putNext _ _ (by decide)
  let t := s19.setPC (pcAt e 4)
  have f19 : Fragment e s19 t (quiet e 19) := by
    apply one (op := .b (-60)) ha.1 (op _ ⟨19,by decide⟩) H19.code H19.run H19.pc rfl rfl
    · exact congrArg s19.setPC (pcForward H19.pc (-60) (by decide))
    · exact Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩
  refine ⟨t,⟨H19.jump 4,?_,?_,?_,?_,?_,?_,done⟩,?_⟩
  all_goals first
    | (rintro l ⟨b,w,ok⟩; exact ⟨b,(f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ (f11 _ _ (f12 _ _ (f13 _ _ (f14 _ _ (f15 _ _ (f16 _ _ (f17 _ _ (f18 _ _ (f19 _ _ w)))))))))))))),ok⟩)
    | (simp (config := {decide := true}) only [t,s19,s18,s17,s16,s15,s14,s13,s12,s11,s10,s9,s8,s7,h.source,h.dest,h.ptr,h.size,h.pos,getNext,getPutOther,getPutSame,getPS,memGet,regPC])

private theorem exitRun (he : Entry m a) (ha : admitted e m a) {s20 : State}
    (h : Row e m a a.size s20 20) :
    Runs e m a s20 [quiet e 20,writeLog e 21 a.cursor,quiet e 22,quiet e 23] := by
  have H20 := h.atPC
  have b := bounds he
  let s21 := (put s20 10 (addr (total a))).advancePC
  have f20 : Fragment e s20 s21 (quiet e 20) := by
    apply one (op := regOp .ADD (r 10) (r 10) (r 9)) ha.1 (op _ ⟨20,by decide⟩) H20.code H20.run H20.pc rfl rfl
    · rw [addRegStep,h.pos,h.size,← BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩
  have H21 : At e a s21 21 := H20.putNext _ _ (by decide)
  have ptr : get s21 2 + addr 0 = addr a.cursor := by
    simp (config := {decide := true}) only [s21,getNext,getPutOther,h.ptr];exact BitVec.add_zero _
  have val : get s21 10 = addr (total a) := by simp (config := {decide := true}) only [s21,getNext,getPutSame]
  obtain ⟨f21,code,w⟩ := emit ha H21.code H21.run H21.sp 21 (r 10) 2 0 a.cursor (total a)
    H21.pc (op _ ⟨21,by decide⟩) ptr val (by omega) he.cursorFit H21.write (fun _ hp => .inl hp)
  let s22 := (s21.setMem (s21.mem.write64 (addr a.cursor) (addr (total a)))).advancePC
  have saved (j : Nat) (lo : 18 ≤ j) (hi : j ≤ 30) : get s22 j = get e.state j := by
    rw [getNext,memGet,H21.saved j lo hi]
  obtain ⟨f,walk,ok⟩ := finish (c := s22) (k := 22) ha H21.run
    (advancePcAt (s := s21.setMem _ ) H21.pc) code H21.sp H21.fp saved 0
    (op _ ⟨22,by decide⟩) (op _ ⟨23,by decide⟩) (after he h.done w)
  exact ⟨f,f20 _ _ (f21 _ _ walk),ok⟩

private theorem loop (he : Entry m a) (ha : admitted e m a) (n i : Nat)
    {s4 : State} (h : Row e m a i s4 4) (eq : i+n = a.size) :
    Runs e m a s4 (loopLog e a i n) := by
  induction n generalizing i s4 <;> (
    have H4 := h.atPC
    have b := bounds he
    let s5 := (s4.setPState (AddWithCarry64 (addr i) (~~~(addr a.size)) true).2).advancePC
    have f4 : Fragment e s4 s5 (quiet e 4) := by
      apply one (op := regOp .SUBS .xzr (r 11) (r 9)) ha.1 (op _ ⟨4,by decide⟩) H4.code H4.run H4.pc rfl rfl
      · rw [cmpStep]
        rw [h.ix,h.size]
      · exact Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩
    have H5 : At e a s5 5 := by
      refine ⟨advancePcAt (s := s4.setPState _) H4.pc,H4.code,H4.run,H4.sp,H4.fp,?_,H4.read,H4.write⟩
      intro j l u
      simp only [s5,getNext,getPS,H4.saved _ l u]
    let dest := if i < a.size then 6 else 20
    let t := s5.setPC (pcAt e dest)
    have f5 : Fragment e s5 t (quiet e 5) := by
      apply one (op := .bCond .CS 60) ha.1 (op _ ⟨5,by decide⟩) H5.code H5.run H5.pc rfl rfl
      · change (if (AddWithCarry64 (addr i) (~~~(addr a.size)) true).2.c then s5.setPC (s5.pc+60) else s5.advancePC) = _
        rw [subC]
        simp only [decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
          Nat.mod_eq_of_lt (by omega : a.size < 2^64),← Nat.not_lt,ite_not]
        unfold t dest
        split
        · exact congrArg s5.setPC (advancePcAt H5.pc)
        · exact congrArg s5.setPC (pcForward H5.pc 60 (by decide))
      · exact Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩
    have row : Row e m a i t dest := by
      refine ⟨H5.jump dest,?_,?_,?_,?_,?_,?_,h.done⟩
      all_goals simp only [t,s5,regPC,getNext,getPS,h.source,h.dest,h.ptr,h.size,h.pos,h.ix]
    rw [loopLog]
    first
    | (simp only [Nat.add_zero] at eq
       subst i
       rw [show dest = 20 by simp [dest]] at row
       obtain ⟨f,w,ok⟩ := exitRun he ha row
       exact ⟨f,f4 _ _ (f5 _ _ w),ok⟩)
    | (have hi : i < a.size := by omega
       rw [show dest = 6 by simp [dest,hi]] at row
       obtain ⟨u,hu,pre⟩ := body he ha row hi
       rename_i n ih
       obtain ⟨f,w,ok⟩ := pre _ (ih (i+1) hu (by omega))
       exact ⟨f,f4 _ _ (f5 _ _ w),ok⟩))

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩
  have agg : get s0 0 = addr a.aggregate := ha.2.argRegs 0 (by simp [argsList])
  have bits : get s0 1 = addr a.bits := ha.2.argRegs 1 (by simp [argsList])
  have ptr : get s0 2 = addr a.cursor := ha.2.argRegs 2 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  let s1 := (put s0 9 (addr a.size)).advancePC
  have f0 : Fragment e s0 s1 (readLog e 0 (a.aggregate+136)) :=
    loadWord (d := 9) (b := 0) (off := 136) ha.1 H0.code H0.run H0.sp H0.pc (op _ ⟨0,by decide⟩)
      (by rw [agg,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H0.read _
        (.inl (cwWithin he.aggFit (by decide : 136+8 ≤ 504) hj)))) (by rw [mem,he.sizeEq])
  have H1 : At e a s1 1 := H0.putNext _ _ (by decide)
  let s2 := (put s1 10 (addr a.pos)).advancePC
  have f1 : Fragment e s1 s2 (readLog e 1 a.cursor) :=
    loadWord (d := 10) (b := 2) (off := 0) ha.1 H1.code H1.run H1.sp H1.pc (op _ ⟨1,by decide⟩)
      (by simp (config := {decide := true}) only [s1,getNext,getPutOther,ptr];exact BitVec.add_zero _)
      (canRead8_of_canRead1 _ _ (fun _ hj => H1.read _
        (.inr (.inr (cwWithin he.cursorFit (by decide : 0+8 ≤ 8) hj))))) (by rw [← he.posEq,← mem];rfl)
  have H2 : At e a s2 2 := H1.putNext _ _ (by decide)
  let s3 := (put s2 0 (addr (src a))).advancePC
  have f2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (op := immOp .ADD 0 0 152) ha.1 (op _ ⟨2,by decide⟩) H2.code H2.run H2.pc rfl rfl
    · rw [stepPtr,show get s2 0 = addr a.aggregate by simp (config := {decide := true}) only [s2,s1,agg,getNext,getPutOther,getPutSame,getPS,memGet,regPC]]
      unfold s3 src addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩
  have H3 : At e a s3 3 := H2.putNext _ _ (by decide)
  let s4 := (put s3 11 (addr 0)).advancePC
  have f3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (op := movZ 11 0) ha.1 (op _ ⟨3,by decide⟩) H3.code H3.run H3.pc rfl rfl
    · exact movZStep _ _ 11 0
    · exact Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩
  have H4 : At e a s4 4 := H3.putNext _ _ (by decide)
  have h : Row e m a 0 s4 4 := by
    refine ⟨H4,?_,?_,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s4,s3,getNext,getPutSame,getPutOther]
    all_goals first
      | (rw [← mem]; exact start)
      | (simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutOther,getPutSame,bits,ptr])
  obtain ⟨f,w,ok⟩ := loop he ha a.size 0 h (Nat.zero_add _)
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

private theorem loopSafe (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (n left : Nat) (le : n+left = a.size) :
    Safe e a (loopLog e a n left) (6+16*left) := by
  induction left generalizing n with
  | zero =>
    rw [loopLog]
    have h : Safe e a [quiet e 22,quiet e 23] 2 :=
      ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
    have hw : Access a true (addr a.cursor) :=
      fun _ hj => .inl (cwWithin he.cursorFit (by decide : 0+8 ≤ 8) hj)
    exact (((h.store 21 _ hw).skip 20).skip 5).skip 4
  | succ j ih =>
    rw [loopLog]
    have hi : n < a.size := by omega
    have hw : Writable a (addr (target a n)) := .inr (targetIn he hi)
    have hr : Readable a (addr (target a n)) := .inr (.inl (targetIn he hi))
    have hs : Readable a (addr (src a+n/8)) := .inl (sourceIn he hi)
    have h := ((ih (n+1) (by omega)).skip 19).skip 18
    have h := ((h.byte 17 _ true hw).skip 16).byte 15 _ false hr
    have h := (((h.skip 14).skip 13).skip 12).skip 11
    have h := (((h.skip 10).skip 9).skip 8).byte 7 _ false hs
    exact (((h.skip 6).skip 5).skip 4).extendFuel (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have size : Access a false (addr (a.aggregate+136)) :=
    fun _ hj => .inl (cwWithin he.aggFit (by decide : 136+8 ≤ 504) hj)
  have ptr : Access a false (addr a.cursor) :=
    fun _ hj => .inr (.inr (cwWithin he.cursorFit (by decide : 0+8 ≤ 8) hj))
  have h := ((loopSafe e he 0 a.size (Nat.zero_add _)).skip 3).skip 2
  exact ((h.load 1 _ ptr).load 0 _ size).extendFuel (by unfold stepBound;omega)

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

  have same (i n : Nat) : loopLog e₁ a i n = loopLog e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [loopLog,quiet,pcAt,writeLog,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      rw [loopLog,loopLog,ih]
      simp only [octetLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,same,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.ProduceCopyBits.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)


private def sampleArgs : Args := ⟨.minimal, 0x2100000, 0x2000038, 0x2200000, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 96 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.aggregate)).write 1 (addr sampleArgs.bits)).write 2 (addr sampleArgs.cursor)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 96
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 96 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 96),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 96 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96))]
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
        (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x21001f8) ∨
        (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) ∨
        (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038) at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.ProduceCopyBits
