import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeOutConsume
import LanternModels.ARM64.lantern_node_out_consumeImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeOutConsume

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeOutConsume
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 16 + 6 * count a + 9 * steps a
abbrev words (_p : Preset) := lantern_node_out_consume.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op



private abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)

private abbrev storeByte : Instr := .str .B8 (r 12) (.Offset (r 2) 8)
private abbrev instruction (i : Nat) : Instr := (#[

  loadOff 11 1 0,loadOff 9 0 16,movZ 10 0,.cbz .W64 false (r 11) 32,
  regOp .SUBS .xzr (r 10) (r 9),.bCond .EQ 24,regOp .ADD (r 12) (r 0) (r 10),
  loadOff 12 12 24,regOp .ADD (r 10) (r 10) (r 12),immOp .SUB 11 11 1,.b (-28),
  regOp .SUB (r 9) (r 9) (r 10),publish (r 9) 0 16,.cbz .W64 false (r 9) 40,
  immOp .ADD 2 0 16,immOp .ADD 0 0 24,regOp .ADD (r 0) (r 0) (r 10),octet 12 0,storeByte,
  immOp .ADD 0 0 1,immOp .ADD 2 2 1,immOp .SUB 9 9 1,
  .cbz .W64 true (r 9) (-20),movZ 0 0,retInst] : Array Instr)[i]!

private theorem op (p : Preset) (i : Fin 25) : Enc p i.val (instruction i.val) := by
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

private theorem byteStep (p : Program) (s : State) (v : BitVec 8)
    (h : get s 12 = v.zeroExtend 64) (hc : s.mem.canWrite (get s 2 + 8) 1 = true) :
    p.evalInst storeByte s = (s.setMem (s.mem.write8 (get s 2 + 8) v)).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5) + 8#64) 1 = true at hc
  change s.readReg64 (.gpr 12#5) = _ at h
  simp [Program.evalInst,storeByte,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc,h,show s.mem.canWrite (s.readReg64 (.gpr 2#5) + 8#64) 1 = true from hc]
  <;> rfl

def octetLog (e : Env) (i : Nat) (w : Bool) (p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨w,addr p,1⟩],none⟩

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 23,quiet e 24]
  | n,left+1 => octetLog e 17 false (src a+n) :: octetLog e 18 true (dst a+n) ::
      quiet e 19 :: quiet e 20 :: quiet e 21 :: quiet e 22 :: loopLog e a (n+1) left

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 17
  done : Progress m a s.mem.read8 n
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (src a+n)
  ptr : get s 2 = addr (lenPtr a+n)
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private structure Copied (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 19
  done : Progress m a s.mem.read8 (n+1)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (src a+n)
  ptr : get s 2 = addr (lenPtr a+n)
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true

private theorem copyOne {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s0 : State} {n left : Nat}
    (h0 : Ready e m a n left s0) (hi : n < count a) :
    ∃ c, Copied e m a n left c ∧ ∀ l, Runs e m a c l →
      Runs e m a s0 (octetLog e 17 false (src a+n) :: octetLog e 18 true (dst a+n) :: l) := by
    have hb := bounds he
    have hr : Readable a (addr (src a+n)) := sourceReadable he hi
    have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) hi)
    let v := s0.mem.read8 (addr (src a+n))
    let s1 := (put s0 12 (v.zeroExtend 64)).advancePC
    have t0 : Fragment e s0 s1 (octetLog e 17 false (src a+n)) := by
      apply one (s := s0) (op := octet 12 0) ha.1 (op _ ⟨17,by decide⟩) h0.code h0.running h0.pcEq rfl rfl
      · rw [loadOctet e.prog s0 12 0 (h0.source.symm ▸ h0.read _ hr),h0.source]
      · exact Event.mk.injEq .. |>.mpr ⟨h0.pcEq,h0.sp,congrArg (fun p => [DataAccess.mk false p 1])
          (show get s0 0 + 0#64 = addr (src a+n) by rw [BitVec.add_zero,h0.source]),rfl⟩
    have pc1 : s1.pc = pcAt e 18 := advancePcAt (s := put s0 12 _) h0.pcEq
    have loc : get s1 2 + 8 = addr (dst a+n) := by
      simp (config := {decide := true}) only [s1,getNext,getPutOther,h0.ptr]
      change addr (lenPtr a+n) + addr 8 = _
      rw [← BitVec.ofNat_add,show lenPtr a+n+8 = dst a+n by unfold dst;omega]
    let buf := s0.mem.write8 (addr (dst a+n)) v
    let s2 := (s1.setMem buf).advancePC
    have t1 : Fragment e s1 s2 (octetLog e 18 true (dst a+n)) := by
      apply one (s := s1) (op := storeByte) ha.1 (op _ ⟨18,by decide⟩) h0.code h0.running pc1 rfl rfl
      · have can : s1.mem.canWrite (get s1 2 + 8) 1 = true := by rw [loc];exact h0.write _ hw
        rw [byteStep _ _ v (by simp (config := {decide := true}) only [s1,getNext,getPutSame]) can,loc]
        rfl
      · exact Event.mk.injEq .. |>.mpr ⟨pc1,h0.sp,congrArg (fun p => [DataAccess.mk true p 1]) loc,rfl⟩
    have code : e.prog.CodeLoaded buf :=
      codeAfterByte ha.1 (by unfold Fits;omega) v (fun p h => ha.2.dataApart p
        (.inr (by unfold Within at *;omega))) h0.code
    have done : Progress m a buf.read8 (n+1) :=
      advance he h0.done hi (read8_write8_eq _ _ _) (fun _ h => read8_write8_ne _ _ h)
    have pc2 : s2.pc = pcAt e 19 := advancePcAt (s := s1.setMem buf) pc1

    obtain ⟨read,write⟩ := bytePerm (addr (dst a+n)) v h0.read h0.write
    refine ⟨s2,⟨code,h0.running,pc2,done,h0.sp,h0.fp,?_,?_,?_,?_,read,write⟩,?_⟩
    · simp (config := {decide := true}) only [s2,s1,memGet,getNext,getPutOther,h0.source]
    · simp (config := {decide := true}) only [s2,s1,memGet,getNext,getPutOther,h0.ptr]
    · simp (config := {decide := true}) only [s2,s1,memGet,getNext,getPutOther,h0.counter]
    · intro k l u
      simp only [s2,s1,getNext,memGet,getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),h0.saved k l u]
    · rintro l ⟨z,w,post⟩
      exact ⟨z,t0 _ _ (t1 _ _ w),post⟩

private structure Bumped (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 21
  done : Progress m a s.mem.read8 (n+1)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (src a+(n+1))
  ptr : get s 2 = addr (lenPtr a+(n+1))
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private theorem increment {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s2 : State} {n left : Nat}
    (h2 : Copied e m a n left s2) :
    ∃ c, Bumped e m a n left c ∧ ∀ l, Runs e m a c l →
      Runs e m a s2 (quiet e 19 :: quiet e 20 :: l) := by
    have code := h2.code
    have pc2 := h2.pcEq
    have done := h2.done
    let s3 := (put s2 0 (addr (src a+(n+1)))).advancePC
    have ti : Fragment e s2 s3 (quiet e 19) := by
      apply one (s := s2) (op := immOp .ADD 0 0 1) ha.1 (op _ ⟨19,by decide⟩) code h2.running pc2 rfl rfl
      · rw [stepPtr,show get s2 0 = addr (src a+n) by
          simp (config := {decide := true}) only [getNext,getPutOther,h2.source],
          show (1 : BitVec 12).zeroExtend 64 = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
      · exact Event.mk.injEq .. |>.mpr ⟨pc2,h2.sp,rfl,rfl⟩
    have pc3 : s3.pc = pcAt e 20 := advancePcAt (s := put s2 0 _) pc2
    let d := (put s3 2 (addr (lenPtr a+(n+1)))).advancePC
    have td : Fragment e s3 d (quiet e 20) := by
      apply one (s := s3) (op := immOp .ADD 2 2 1) ha.1 (op _ ⟨20,by decide⟩) code h2.running pc3 rfl rfl
      · rw [stepPtr,show get s3 2 = addr (lenPtr a+n) by
          simp (config := {decide := true}) only [s3,getNext,getPutOther,h2.ptr],
          show (1 : BitVec 12).zeroExtend 64 = addr 1 from rfl,← BitVec.ofNat_add,Nat.add_assoc]
      · exact Event.mk.injEq .. |>.mpr ⟨pc3,h2.sp,rfl,rfl⟩
    have pd : d.pc = pcAt e 21 := advancePcAt (s := put s3 2 _) pc3

    refine ⟨d,⟨code,h2.running,pd,done,h2.sp,h2.fp,?_,?_,?_,?_,h2.read,h2.write⟩,?_⟩
    · simp (config := {decide := true}) only [d,s3,getNext,getPutOther,getPutSame]
    · simp (config := {decide := true}) only [d,getNext,getPutSame]
    · simp (config := {decide := true}) only [d,s3,getNext,getPutOther,h2.counter]
    · intro j l u
      simp only [d,s3,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 2 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 0 < 18)),h2.saved j l u]
    · rintro l ⟨z,w,post⟩
      exact ⟨z,ti _ _ (td _ _ w),post⟩


private structure Tallied (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 22
  done : Progress m a s.mem.read8 (n+1)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (src a+(n+1))
  ptr : get s 2 = addr (lenPtr a+(n+1))
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true



private theorem decrement {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {d : State} {n left : Nat}
    (hd : Bumped e m a n (left+1) d) :
    ∃ f, Tallied e m a n left f ∧ Fragment e d f (quiet e 21) := by
    have pd := hd.pcEq
    have code := hd.code
    have done := hd.done
    let f := (put d 9 (addr (left+1) - 1)).advancePC
    have dec := predStep e.prog d
    have eq : get d 9 = addr (left+1) := by
      simp (config := {decide := true}) only [hd.counter]
    rw [eq] at dec
    have tf : Fragment e d f (quiet e 21) :=
      one (s := d) ha.1 (op _ ⟨21,by decide⟩) code hd.running pd rfl rfl dec
        (Event.mk.injEq .. |>.mpr ⟨pd,hd.sp,rfl,rfl⟩)
    have pcf : f.pc = pcAt e 22 := advancePcAt (s := put d 9 _) pd
    have cnt : get f 9 = addr left := by
      simp only [f,getNext,getPutSame _ 9 _ (by decide),BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (addr left) 1

    refine ⟨f,⟨code,hd.running,pcf,done,hd.sp,hd.fp,?_,?_,cnt,?_,hd.read,hd.write⟩,tf⟩
    · simp (config := {decide := true}) only [f,getNext,getPutOther,hd.source]
    · simp (config := {decide := true}) only [f,getNext,getPutOther,hd.ptr]
    · intro j l u
      simp only [f,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18)),hd.saved j l u]

private theorem resume {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {f : State} {n j : Nat} (hf : Tallied e m a n j f)
    (p : BitVec 64) (pc : (f.setPC p).pc = pcAt e 17) :
    Ready e m a (n+1) j (f.setPC p) :=
  ⟨hf.code,hf.running,pc,hf.done,hf.sp,hf.fp,hf.source,hf.ptr,hf.counter,hf.saved,hf.read,hf.write⟩

private theorem repeatOrReturn {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {d : State} {n left : Nat}
    (hd : Bumped e m a n (left+1) d) (le : n+(left+1) = count a)
    (ih : ∀ j, left = j+1 → ∀ {b}, Ready e m a (n+1) (j+1) b → Runs e m a b (loopLog e a (n+1) (j+1))) :
    Runs e m a d (quiet e 21 :: quiet e 22 :: loopLog e a (n+1) left) := by
    obtain ⟨f,hf,tf⟩ := decrement ha hd
    have pcf := hf.pcEq
    have cnt := hf.counter
    have code := hf.code
    have done := hf.done
    let delta := (-20 : BitVec 64)
    let g := if addr left = 0 then f.advancePC else f.setPC (f.pc+delta)
    have br : e.prog.evalInst (.cbz .W64 true (r 9) delta) f = g := by
      change f.readReg64 (r 9) = _ at cnt
      simp [Program.evalInst,execInstWithSvc,State.readReg,cnt,g,beq_iff_eq,ne_eq,ite_not]
    have t3 : Fragment e f g (quiet e 22) :=
      one (s := f) ha.1 (op _ ⟨22,by decide⟩) code hf.running pcf rfl rfl br
        (Event.mk.injEq .. |>.mpr ⟨pcf,hf.sp,rfl,rfl⟩)

    suffices run : Runs e m a g (loopLog e a (n+1) left) by
      obtain ⟨z,w,post⟩ := run
      exact ⟨z,tf _ _ (t3 _ _ w),post⟩

    have saved := hf.saved
    cases left with
    | zero =>
      unfold g
      rw [ite_eq_left (show addr 0 = 0 from rfl),loopLog]
      have pos : f.advancePC.pc = pcAt e 23 := advancePcAt pcf
      rw [show n+1 = count a by omega] at done
      have result : Post m a 0 f.mem.read8 := after he done
      exact finish ha (c := f.advancePC) hf.running pos code hf.sp hf.fp
        (fun k l u => by rw [getNext];exact saved k l u) 0
        (op _ ⟨23,by decide⟩) (op _ ⟨24,by decide⟩) result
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

private def tailLog (e : Env) (a : Args) :=
  if count a = 0 then [quiet e 23,quiet e 24]
  else quiet e 14 :: quiet e 15 :: quiet e 16 :: loopLog e a 0 (count a)

private def compactLog (e : Env) (a : Args) :=
  quiet e 11 :: writeLog e 12 (lenPtr a) :: quiet e 13 :: tailLog e a

private theorem compact {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {u : State} (pc : u.pc = pcAt e 11)
    (run : u.status = .Running) (sp : u.sp = e.state.sp) (fp : floatingState u = floatingState e.state)
    (mem : u.mem = e.state.mem) (base : get u 0 = addr a.list)
    (size : get u 9 = addr a.size) (drop : get u 10 = addr (cut a))
    (saved : ∀ j, 18 ≤ j → j ≤ 30 → get u j = get e.state j) :
    Runs e m a u (compactLog e a) := by
  have b := bounds he
  have orig : u.mem.read8 = m := by rw [mem];exact funext ha.2.memory
  have loaded : e.prog.CodeLoaded u.mem := mem.symm ▸ ha.2.loaded
  have read : ∀ q, Readable a q → u.mem.canRead q 1 = true := by rw [mem];exact ha.2.readPerm
  have write : ∀ q, Writable a q → u.mem.canWrite q 1 = true := by
    rw [mem];exact fun q hq => (ha.2.writePerm q hq).2
  let y := (put u 9 (addr (count a))).advancePC
  have ty : Fragment e u y (quiet e 11) := by
    apply one (s := u) (op := regOp .SUB (r 9) (r 9) (r 10)) ha.1 (op _ ⟨11,by decide⟩)
      loaded run pc rfl rfl
    · rw [subRegStep,size,drop,show addr a.size - addr (cut a) = addr (count a) by
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,count,Nat.sub_add_cancel (stop he)]]
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩
  have py : y.pc = pcAt e 12 := advancePcAt (s := put u 9 (addr (count a))) pc
  let buf := u.mem.write64 (addr (lenPtr a)) (addr (count a))
  let v := (y.setMem buf).advancePC
  have out : get y 0 + addr 16 = addr (lenPtr a) := by
    simp (config := {decide := true}) only [y,getNext,getPutOther,base,← BitVec.ofNat_add];rfl
  have val : y.readReg64 (r 9) = addr (count a) := by
    change get y 9 = _
    simp (config := {decide := true}) only [y,getNext,getPutSame]
  obtain ⟨tv,code,wr⟩ := emit (b := y) ha loaded run sp 12 (r 9) 0 16 (lenPtr a) (count a)
    py (op _ ⟨12,by decide⟩) out val (by omega) (by unfold Fits;omega) write (fun _ hp => .inl hp)
  have hw : v.pc = pcAt e 13 := advancePcAt (s := y.setMem buf) py
  have w0 : Write m (lenPtr a) (count a) buf.read8 := by rw [← orig];exact wr
  obtain ⟨rd,ww⟩ := permission (addr (lenPtr a)) (addr (count a)) read write
  have cnt : get v 9 = addr (count a) := by rw [show get v 9 = get y 9 from rfl]; exact val
  have old (j : Nat) (l : 18 ≤ j) (h : j ≤ 30) : get v j = get e.state j := by
    simp only [v,y,memGet,getNext,getPutOther _ _ _ _ (apartReg l h (by decide : 9 < 18)),saved j l h]
  let w := if count a = 0 then v.setPC (v.pc+40) else v.advancePC
  have t : Fragment e v w (quiet e 13) := by
    apply one (s := v) ha.1 (op _ ⟨13,by decide⟩) code run hw rfl rfl
    · change e.prog.evalInst (.cbz .W64 false (r 9) 40) v = _
      have eq : addr (count a) = 0#64 ↔ count a = 0 := by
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
    exact ⟨z,ty _ _ (tv _ _ (t _ _ walk)),ok⟩
  unfold w tailLog
  split
  next hz =>
    have pos : (v.setPC (v.pc+40)).pc = pcAt e 23 := pcForward hw 40 (by decide)
    have post : Post m a 0 v.mem.read8 := by apply after he;rw [hz];exact start w0
    exact finish ha (c := v.setPC (v.pc+40)) run pos code sp fp
      (fun j l u => by rw [regPC];exact old j l u) 0 (op _ ⟨23,by decide⟩) (op _ ⟨24,by decide⟩) post
  next nz =>
    let x := v.advancePC
    have px : x.pc = pcAt e 14 := advancePcAt hw
    let x1 := (put x 2 (addr (lenPtr a))).advancePC
    have t1 : Fragment e x x1 (quiet e 14) := by
      apply one (s := x) (op := immOp .ADD 2 0 16) ha.1 (op _ ⟨14,by decide⟩) code run px rfl rfl
      · rw [stepPtr]; unfold x1
        simp (config := {decide := true}) only [x,v,y,getNext,memGet,getPutOther,base,
          show (16 : BitVec 12).zeroExtend 64 = addr 16 from rfl,← BitVec.ofNat_add] <;> rfl
      · exact Event.mk.injEq .. |>.mpr ⟨px,sp,rfl,rfl⟩
    have p1 : x1.pc = pcAt e 15 := advancePcAt (s := put x 2 (addr (lenPtr a))) px
    let x2 := (put x1 0 (addr (dst a))).advancePC
    have t2 : Fragment e x1 x2 (quiet e 15) := by
      apply one (s := x1) (op := immOp .ADD 0 0 24) ha.1 (op _ ⟨15,by decide⟩) code run p1 rfl rfl
      · rw [stepPtr]; unfold x2
        simp (config := {decide := true}) only [x1,x,v,y,getNext,memGet,getPutOther,base,
          show (24 : BitVec 12).zeroExtend 64 = addr 24 from rfl,← BitVec.ofNat_add,dst,lenPtr,Nat.add_assoc] <;> rfl
      · exact Event.mk.injEq .. |>.mpr ⟨p1,sp,rfl,rfl⟩
    have p2 : x2.pc = pcAt e 16 := advancePcAt (s := put x1 0 (addr (dst a))) p1
    let x3 := (put x2 0 (addr (src a))).advancePC
    have t3 : Fragment e x2 x3 (quiet e 16) := by
      apply one (s := x2) (op := regOp .ADD (r 0) (r 0) (r 10)) ha.1 (op _ ⟨16,by decide⟩) code run p2 rfl rfl
      · rw [addRegStep];unfold x3
        simp (config := {decide := true}) only [x2,x1,x,v,y,getNext,memGet,getPutOther,getPutSame,drop,
          ← BitVec.ofNat_add] <;> rfl
      · exact Event.mk.injEq .. |>.mpr ⟨p2,sp,rfl,rfl⟩
    have p3 : x3.pc = pcAt e 17 := advancePcAt (s := put x2 0 (addr (src a))) p2
    have ready : Ready e m a 0 (count a) x3 := by
      refine ⟨code,run,p3,start w0,sp,fp,?_,?_,?_,?_,rd,ww⟩
      · simp (config := {decide := true}) only [x3,getNext,getPutSame,Nat.add_zero]
      · simp (config := {decide := true}) only [x3,x2,x1,getNext,getPutSame,getPutOther,Nat.add_zero]
      · simp (config := {decide := true}) only [x3,x2,x1,x,getNext,getPutOther,cnt]
      · intro j l h
        simp only [x3,x2,x1,x,getNext,getPutOther _ _ _ _ (apartReg l h (by decide : 0 < 18)),
          getPutOther _ _ _ _ (apartReg l h (by decide : 2 < 18)),old j l h]
    obtain ⟨i,hi⟩ : ∃ i, count a = i+1 := ⟨count a-1,by omega⟩
    rw [hi] at ready ⊢
    obtain ⟨z,wf,post⟩ := loop he ha ready (by omega)
    exact ⟨z,t1 _ _ (t2 _ _ (t3 _ _ wf)),post⟩


private def scanLog (e : Env) (a : Args) : Nat → Nat → List Event
  | i,0 => quiet e 3 :: (if a.requested ≤ i then compactLog e a
    else quiet e 4 :: quiet e 5 :: compactLog e a)
  | i,n+1 => quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: readLog e 7 (dst a+a.offset i) ::
      quiet e 8 :: quiet e 9 :: quiet e 10 :: scanLog e a (i+1) n

private structure Scanning (e : Env) (a : Args) (i k : Nat) (u : State) : Prop where
  pc : u.pc = pcAt e k
  run : u.status = .Running
  sp : u.sp = e.state.sp
  fp : floatingState u = floatingState e.state
  mem : u.mem = e.state.mem
  base : get u 0 = addr a.list
  size : get u 9 = addr a.size
  pos : get u 10 = addr (a.offset i)
  left : get u 11 = addr (a.requested-i)
  old : ∀ j, 18 ≤ j → j ≤ 30 → get u j = get e.state j

private theorem advanceEvent {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {u : State} {i : Nat} (h : Scanning e a i 6 u)
    (hi : i < a.events) (hr : i < a.requested) :
    ∃ v, Scanning e a (i+1) 3 v ∧ ∀ l, Runs e m a v l → Runs e m a u
      (quiet e 6 :: readLog e 7 (dst a+a.offset i) :: quiet e 8 :: quiet e 9 :: quiet e 10 :: l) := by
  have code : e.prog.CodeLoaded u.mem := h.mem.symm ▸ ha.2.loaded
  let x := (put u 12 (addr (a.list+a.offset i))).advancePC
  have f6 : Fragment e u x (quiet e 6) := by
    apply one (s := u) (op := regOp .ADD (r 12) (r 0) (r 10)) ha.1 (op _ ⟨6,by decide⟩) code h.run h.pc rfl rfl
    · rw [addRegStep,h.base,h.pos,← BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have p7 : x.pc = pcAt e 7 := advancePcAt (s := put u 12 _) h.pc
  let len := u64At m (dst a+a.offset i)
  let y := (put x 12 (addr len)).advancePC
  have ptr : get x 12 + addr 24 = addr (dst a+a.offset i) := by
    simp (config := {decide := true}) only [x,getNext,getPutSame,← BitVec.ofNat_add]
    congr 1;unfold dst lenPtr;omega
  have orig : x.mem = e.state.mem := h.mem
  have f7 : Fragment e x y (readLog e 7 (dst a+a.offset i)) :=
    loadWord (s := x) (d := 12) (b := 12) (off := 24) ha.1 code h.run h.sp p7 (op _ ⟨7,by decide⟩) ptr
      (by rw [orig];exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (eventAccess he hi _ hj)))
      (by rw [orig,show e.state.mem.read8 = m from funext ha.2.memory])
  have p8 : y.pc = pcAt e 8 := advancePcAt (s := put x 12 _) p7
  let z := (put y 10 (addr (a.offset (i+1)))).advancePC
  have f8 : Fragment e y z (quiet e 8) := by
    apply one (s := y) (op := regOp .ADD (r 10) (r 10) (r 12)) ha.1 (op _ ⟨8,by decide⟩) code h.run p8 rfl rfl
    · rw [addRegStep];unfold z
      simp (config := {decide := true}) only [y,x,getNext,getPutOther,getPutSame,h.pos,len,← BitVec.ofNat_add,(scan he hi).2.2]
    · exact Event.mk.injEq .. |>.mpr ⟨p8,h.sp,rfl,rfl⟩
  have p9 : z.pc = pcAt e 9 := advancePcAt (s := put y 10 _) p8
  let w := (put z 11 (addr (a.requested-(i+1)))).advancePC
  have f9 : Fragment e z w (quiet e 9) := by
    apply one (s := z) (op := immOp .SUB 11 11 1) ha.1 (op _ ⟨9,by decide⟩) code h.run p9 rfl rfl
    · change (put z 11 (AddWithCarry64 (get z 11) (~~~1) true).1).advancePC = _
      have dec : addr (a.requested-i) - 1 = addr (a.requested-(i+1)) := by
        change addr (a.requested-i) - addr 1 = _
        rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,
          show a.requested-(i+1)+1 = a.requested-i by omega]
      rw [subResult]
      have left : get z 11 = addr (a.requested-i) := by
        simp (config := {decide := true}) only [z,y,x,getNext,getPutOther,h.left]
      rw [left,dec]
    · exact Event.mk.injEq .. |>.mpr ⟨p9,h.sp,rfl,rfl⟩
  have p10 : w.pc = pcAt e 10 := advancePcAt (s := put z 11 _) p9
  let v := w.setPC (w.pc + (-28))
  have f10 : Fragment e w v (quiet e 10) :=
    one (s := w) ha.1 (op _ ⟨10,by decide⟩) code h.run p10 rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨p10,h.sp,rfl,rfl⟩)
  refine ⟨v,⟨pcForward p10 (-28) (by decide),h.run,h.sp,h.fp,h.mem,?_,?_,?_,?_,?_⟩,?_⟩
  · simp (config := {decide := true}) only [v,w,z,y,x,getPc,getNext,getPutOther,h.base]
  · simp (config := {decide := true}) only [v,w,z,y,x,getPc,getNext,getPutOther,h.size]
  · simp (config := {decide := true}) only [v,w,z,getPc,getNext,getPutOther,getPutSame]
  · simp (config := {decide := true}) only [v,w,getPc,getNext,getPutSame]
  · intro j l r
    simp only [v,w,z,y,x,getPc,getNext,getPutOther _ _ _ _ (apartReg l r (by decide : 12 < 18)),
      getPutOther _ _ _ _ (apartReg l r (by decide : 10 < 18)),
      getPutOther _ _ _ _ (apartReg l r (by decide : 11 < 18)),h.old j l r]
  · rintro l ⟨t,walk,post⟩
    exact ⟨t,f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ walk)))),post⟩

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem scanRun {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {u : State} (n i : Nat) (h : Scanning e a i 3 u) (le : i+n = steps a) :
    Runs e m a u (scanLog e a i n) := by
  suffices step : ∀ n i u, Scanning e a i 3 u → i+n = steps a →
      (∀ j, n = j+1 → ∀ v, Scanning e a (i+1) 3 v → Runs e m a v (scanLog e a (i+1) j)) →
      Runs e m a u (scanLog e a i n) by
    induction n generalizing i u with
    | zero => exact step _ _ _ h le (by intros;omega)
    | succ j ih =>
      apply step _ _ _ h le
      intro k hk v hv
      rw [show k = j by omega];exact ih _ hv (by omega)
  intro n i u h le ih
  suffices run : Runs e m a u (scanLog e a i n) by exact run
  · have code : e.prog.CodeLoaded u.mem := h.mem.symm ▸ ha.2.loaded
    let x := if a.requested ≤ i then u.setPC (u.pc+32) else u.advancePC
    have f3 : Fragment e u x (quiet e 3) := by
      apply one (s := u) (op := .cbz .W64 false (r 11) 32) ha.1 (op _ ⟨3,by decide⟩) code h.run h.pc rfl rfl
      · have left := h.left
        change u.readReg64 (r 11) = _ at left
        simp [Program.evalInst,execInstWithSvc,State.readReg,left,x,beq_iff_eq,remaining he]
      · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩

    by_cases hz : a.requested ≤ i
    · have eq : n = 0 := by unfold steps at le;omega
      subst n
      rw [scanLog,ite_eq_left hz]
      unfold x at f3
      rw [ite_eq_left hz] at f3
      have pos : get u 10 = addr (cut a) := by rw [h.pos,show i = steps a by omega];rfl
      obtain ⟨t,w,post⟩ := compact (u := u.setPC (u.pc+32)) he ha (pcForward h.pc 32 (by decide))
        h.run h.sp h.fp h.mem h.base h.size pos h.old
      exact ⟨t,f3 _ _ w,post⟩
    unfold x at f3
    rw [ite_eq_right hz] at f3
    let y := (u.advancePC.setPState (AddWithCarry64 (addr (a.offset i)) (~~~addr a.size) true).2).advancePC
    have p4 : u.advancePC.pc = pcAt e 4 := advancePcAt h.pc
    have f4 : Fragment e u.advancePC y (quiet e 4) := by
      apply one (s := u.advancePC) (op := regOp .SUBS .xzr (r 10) (r 9)) ha.1 (op _ ⟨4,by decide⟩) code h.run p4 rfl rfl
      · rw [cmpStep,getNext,getNext,h.pos,h.size]
      · exact Event.mk.injEq .. |>.mpr ⟨p4,h.sp,rfl,rfl⟩
    have p5 : y.pc = pcAt e 5 := advancePcAt (s := u.advancePC.setPState _) p4
    let z := if i = a.events then y.setPC (y.pc+24) else y.advancePC
    have f5 : Fragment e y z (quiet e 5) := by
      apply one (s := y) (op := .bCond .EQ 24) ha.1 (op _ ⟨5,by decide⟩) code h.run p5 rfl rfl
      · change (if ConditionHolds .EQ (AddWithCarry64 (addr (a.offset i)) (~~~addr a.size) true).2 then _ else _) = _
        simp only [condEQ,decide_eq_true_eq,boundary he (show i ≤ steps a by omega),z]
      · exact Event.mk.injEq .. |>.mpr ⟨p5,h.sp,rfl,rfl⟩
    cases n with
    | zero =>
      have eq : i = steps a := by omega
      have fin : i = a.events := by unfold steps at le;omega
      unfold z at f5
      rw [ite_eq_left fin] at f5
      rw [scanLog,ite_eq_right hz]
      have pos : get u 10 = addr (cut a) := by rw [h.pos,eq];rfl
      obtain ⟨t,w,post⟩ := compact (u := y.setPC (y.pc+24)) he ha (pcForward p5 24 (by decide))
        h.run h.sp h.fp h.mem h.base h.size pos h.old
      exact ⟨t,f3 _ _ (f4 _ _ (f5 _ _ w)),post⟩
    | succ j =>
      have hi := beforeLast le
      unfold z at f5
      rw [ite_eq_right (Nat.ne_of_lt hi.2)] at f5
      rw [scanLog]
      obtain ⟨v,hv,go⟩ := advanceEvent (u := y.advancePC) he ha
        ⟨advancePcAt p5,h.run,h.sp,h.fp,h.mem,h.base,h.size,h.pos,h.left,h.old⟩ hi.2 hi.1
      obtain ⟨t,w,post⟩ := go _ (ih j rfl v hv)
      exact ⟨t,f3 _ _ (f4 _ _ (f5 _ _ w)),post⟩

private def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.amount :: readLog e 1 (lenPtr a) :: quiet e 2 :: scanLog e a 0 (steps a)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc

  have base : get s0 0 = addr a.list := ha.2.argRegs 0 (by simp [argsList])
  have amt : get s0 1 = addr a.amount := ha.2.argRegs 1 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  let s1 := (put s0 11 (addr a.requested)).advancePC
  have t0 : Fragment e s0 s1 (readLog e 0 a.amount) :=
    loadWord (s := s0) (d := 11) (b := 1) (off := 0)
      ha.1 ha.2.loaded ha.2.running rfl pc0 (op _ ⟨0,by decide⟩)
      (by rw [amt];exact BitVec.add_zero _) (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
        (.inl (cwWithin he.amountFit (by decide : 0+8 ≤ 8) hj)))) (by rw [mem,he.amountEq])
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 11 (addr a.requested)) pc0
  let s2 := (put s1 9 (addr a.size)).advancePC
  have t1 : Fragment e s1 s2 (readLog e 1 (lenPtr a)) :=
    loadWord (s := s1) (d := 9) (b := 0) (off := 16)
      ha.1 ha.2.loaded ha.2.running rfl pc1 (op _ ⟨1,by decide⟩)
      (by simp (config := {decide := true}) only [s1,getNext,getPutOther,base,← BitVec.ofNat_add];rfl)
      (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
        (.inr (cwWithin he.listFit (by omega : 16+8 ≤ 24+a.size) hj)))) (by rw [← he.sizeEq,← mem];rfl)
  have pc2 : s2.pc = pcAt e 2 := advancePcAt (s := put s1 9 (addr a.size)) pc1
  have old (j : Nat) (l : 18 ≤ j) (h : j ≤ 30) : get s2 j = get e.state j := by
    simp only [s2,s1,getNext,getPutOther _ _ _ _ (apartReg l h (by decide : 9 < 18)),
      getPutOther _ _ _ _ (apartReg l h (by decide : 11 < 18)),s0]
  let s3 := (put s2 10 (addr 0)).advancePC
  have t2 : Fragment e s2 s3 (quiet e 2) :=
    one (s := s2) ha.1 (op _ ⟨2,by decide⟩) ha.2.loaded ha.2.running pc2 rfl rfl
      (movZStep _ _ 10 0) (Event.mk.injEq .. |>.mpr ⟨pc2,rfl,rfl,rfl⟩)
  have H : Scanning e a 0 3 s3 := by
    refine ⟨advancePcAt (s := put s2 10 _) pc2,ha.2.running,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,base]
    · simp (config := {decide := true}) only [s3,s2,getNext,getPutOther,getPutSame]
    · simp (config := {decide := true}) only [s3,getNext,getPutSame,first he]
    · simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,getPutSame,Nat.sub_zero]
    · intro j l r
      simp only [s3,getNext,getPutOther _ _ _ _ (apartReg l r (by decide : 10 < 18)),old j l r]
  obtain ⟨z,w,post⟩ := scanRun he ha (steps a) 0 H (Nat.zero_add _)
  exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ w)),post⟩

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
    Safe e a (loopLog e a n left) (2+6*left) := by
  induction left generalizing n with
  | zero => rw [loopLog];exact ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  | succ j ih =>
    rw [loopLog]
    have b := bounds he
    have h := ((((ih (n+1) (by omega)).skip 22).skip 21).skip 20).skip 19
    have hw : Writable a (addr (dst a+n)) := .inr (inRange (by omega) (by omega))
    have hr : Readable a (addr (src a+n)) := sourceReadable he (by omega)
    exact ((h.byte 18 _ true hw).byte 17 _ false hr).extendFuel (by omega)


private theorem compactSafe (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) :
    Safe e a (compactLog e a) (8+6*count a) := by
  have store : Access a true (addr (lenPtr a)) :=
    fun _ hj => Or.inl (cwWithin (show Fits (lenPtr a) 8 by
      have := bounds he;unfold Fits;omega) (by decide : 0+8 ≤ 8) hj)
  have tail : Safe e a (tailLog e a) (5+6*count a) := by
    unfold tailLog
    split
    · exact ⟨by simp [quiet],rfl,by simp [quiet],by simp <;> omega⟩
    · exact ((((loopSafe e he 0 (count a) (Nat.zero_add _)).skip 16).skip 15).skip 14).extendFuel (by omega)
  exact (((tail.skip 13).store 12 _ store).skip 11).extendFuel (by omega)


private theorem scanSafe (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (i n : Nat) (le : i+n = steps a) : Safe e a (scanLog e a i n) (11+6*count a+8*n) := by
  induction n generalizing i with
  | zero =>
    have c := compactSafe e he
    rw [scanLog]
    split
    · exact (c.skip 3).extendFuel (by omega)
    · exact (((c.skip 5).skip 4).skip 3).extendFuel (by omega)
  | succ j ih =>
    rw [scanLog]
    have c := (((ih (i+1) (by omega)).skip 10).skip 9).skip 8
    have l := c.load 7 _ (eventAccess he (beforeLast le).2)
    exact ((((l.skip 6).skip 5).skip 4).skip 3).extendFuel (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have amt : Access a false (addr a.amount) :=
    fun _ hj => Or.inl (cwWithin he.amountFit (by decide : 0+8 ≤ 8) hj)
  have len : Access a false (addr (lenPtr a)) :=
    fun _ hj => Or.inr (cwWithin he.listFit (by omega : 16+8 ≤ 24+a.size) hj)
  have t := (scanSafe e he 0 (steps a) (Nat.zero_add _)).skip 2
  exact ((t.load 1 _ len).load 0 _ amt).extendFuel (by unfold stepBound;omega)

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
  have scanSame (i n : Nat) : scanLog e₁ a i n = scanLog e₂ a i n := by
    induction n generalizing i with
    | zero =>
      simp only [scanLog,compactLog,tailLog,same,writeLog,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ j ih =>
      rw [scanLog,scanLog,ih]
      simp only [readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,scanSame,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeOutConsume.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)


private def sampleArgs : Args := ⟨.minimal, 0x2200000, 0x2100000, 0, 0, 0, fun _ => 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 100 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.list)).write 1 (addr sampleArgs.amount)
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

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    case complete => exact ⟨rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    case boundaries => intro i hi;change i ≤ 0 at hi;rw [show i = 0 by omega];rfl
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
      change (0x2200010 ≤ q.toNat ∧ q.toNat < 0x2200018) ∨
        (0x2200018 ≤ q.toNat ∧ q.toNat < 0x2200018) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 100) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200018) at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change (0x2200010 ≤ q.toNat ∧ q.toNat < 0x2200018) ∨
        (0x2200018 ≤ q.toNat ∧ q.toNat < 0x2200018) at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.NodeOutConsume
