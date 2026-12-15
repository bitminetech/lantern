import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeEth1BlockDrop
import LanternModels.ARM64.lantern_node_eth1_block_dropImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeEth1BlockDrop

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1BlockDrop
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 10 + 5 * count a
abbrev words (_p : Preset) := lantern_node_eth1_block_drop.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op




private abbrev product := Instr.dataProc3 .W64 .MADD (r 9) (r 9) (r 10) .xzr
private abbrev instruction (i : Nat) : Instr := (#[
  loadOff 9 1 0,.cbz .W64 false (r 9) 44,immOp .SUB 9 9 1,publish (r 9) 1 0,
  .cbz .W64 false (r 9) 32,movZ 10 11,product,loadOff 12 0 88,publish (r 12) 0 0,
  immOp .ADD 0 0 8,immOp .SUB 9 9 1,.cbz .W64 true (r 9) (-16),movZ 0 0,retInst] : Array Instr)[i]!

private theorem productStep (p : Program) (s : State) :
    p.evalInst product s = (put s 9 (get s 9 * get s 10)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,show s.readReg64 .xzr = 0#64 from rfl]
  <;> rfl

private theorem op (p : Preset) (i : Fin 14) : Enc p i.val (instruction i.val) := by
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



def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 12,quiet e 13]
  | n,left+1 => readLog e 7 (src a+n*8) :: writeLog e 8 (dst a+n*8) ::
      quiet e 9 :: quiet e 10 :: quiet e 11 :: loopLog e a (n+1) left

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 7
  done : Progress m a s.mem.read8 n
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (dst a+n*8)
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private structure Bumped (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 10
  done : Progress m a s.mem.read8 (n+1)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (dst a+(n+1)*8)
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true



private theorem moveWord {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {u : State} {n left : Nat} (h : Ready e m a n left u) (hi : n < count a) :
    ∃ v, Bumped e m a n left v ∧ ∀ l, Runs e m a v l →
      Runs e m a u (readLog e 7 (src a+n*8) :: writeLog e 8 (dst a+n*8) :: quiet e 9 :: l) := by
  have hb := wordBounds he hi
  let val := u64At u.mem.read8 (src a+n*8)
  let x := (put u 12 (addr val)).advancePC
  have ptr : get u 0 + addr 88 = addr (src a+n*8) := by
    rw [h.source,← BitVec.ofNat_add]
    congr 1;unfold src dst;omega
  have f7 : Fragment e u x (readLog e 7 (src a+n*8)) :=
    loadWord (s := u) (d := 12) (b := 0) (off := 88) ha.1 h.code h.running h.sp h.pcEq
      (op _ ⟨7,by decide⟩) ptr (canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (accessRead he hi _ hj))) rfl
  have p8 : x.pc = pcAt e 8 := advancePcAt (s := put u 12 _) h.pcEq
  have loc : get x 0 = addr (dst a+n*8) := by
    simp (config := {decide := true}) only [x,getNext,getPutOther,h.source]
  have data : x.readReg64 (r 12) = addr val := by
    change get x 12 = _
    simp (config := {decide := true}) only [x,getNext,getPutSame]
  let buf := u.mem.write64 (addr (dst a+n*8)) (addr val)
  let y := (x.setMem buf).advancePC
  obtain ⟨f8,code,w⟩ := emit (b := x) ha h.code h.running h.sp 8 (r 12) 0 0 (dst a+n*8) val p8
    (op _ ⟨8,by decide⟩) (by rw [loc];exact BitVec.add_zero _) data (SeenSize.u64At_lt _ _)
    hb.1 h.write (allow hi)
  have p9 : y.pc = pcAt e 9 := advancePcAt (s := x.setMem buf) p8
  let v := (put y 0 (addr (dst a+(n+1)*8))).advancePC
  have f9 : Fragment e y v (quiet e 9) := by
    apply one (s := y) (op := immOp .ADD 0 0 8) ha.1 (op _ ⟨9,by decide⟩) code h.running p9 rfl rfl
    · rw [stepPtr,show get y 0 = addr (dst a+n*8) by rw [show get y 0 = get x 0 from rfl,loc],
        show (8 : BitVec 12).zeroExtend 64 = addr 8 from rfl,← BitVec.ofNat_add,
        show dst a+n*8+8 = dst a+(n+1)*8 by omega]
    · exact Event.mk.injEq .. |>.mpr ⟨p9,h.sp,rfl,rfl⟩
  obtain ⟨rd,wr⟩ := permission (addr (dst a+n*8)) (addr val) h.read h.write
  refine ⟨v,⟨code,h.running,advancePcAt (s := put y 0 _) p9,advance he h.done hi w,
    h.sp,h.fp,?_,?_,?_,rd,wr⟩,?_⟩
  · simp (config := {decide := true}) only [v,getNext,getPutSame]
  · simp (config := {decide := true}) only [v,y,x,memGet,getNext,getPutOther,h.counter]
  · intro j lo up
    simp only [v,y,x,memGet,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 12 < 18)),h.saved j lo up]
  · rintro l ⟨t,walk,post⟩
    exact ⟨t,f7 _ _ (f8 _ _ (f9 _ _ walk)),post⟩

private structure Tallied (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e 11
  done : Progress m a s.mem.read8 (n+1)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  source : get s 0 = addr (dst a+(n+1)*8)
  counter : get s 9 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true



private theorem decrement {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {d : State} {n left : Nat}
    (hd : Bumped e m a n (left+1) d) :
    ∃ f, Tallied e m a n left f ∧ Fragment e d f (quiet e 10) := by
    have pd := hd.pcEq
    have code := hd.code
    have done := hd.done
    let f := (put d 9 (addr (left+1) - 1)).advancePC
    have dec := predStep e.prog d
    have eq : get d 9 = addr (left+1) := by
      simp (config := {decide := true}) only [hd.counter]
    rw [eq] at dec
    have tf : Fragment e d f (quiet e 10) :=
      one (s := d) ha.1 (op _ ⟨10,by decide⟩) code hd.running pd rfl rfl dec
        (Event.mk.injEq .. |>.mpr ⟨pd,hd.sp,rfl,rfl⟩)
    have pcf : f.pc = pcAt e 11 := advancePcAt (s := put d 9 _) pd
    have cnt : get f 9 = addr left := by
      simp only [f,getNext,getPutSame _ 9 _ (by decide),BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (addr left) 1

    refine ⟨f,⟨code,hd.running,pcf,done,hd.sp,hd.fp,?_,cnt,?_,hd.read,hd.write⟩,tf⟩
    · simp (config := {decide := true}) only [f,getNext,getPutOther,hd.source]
    · intro j l u
      simp only [f,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18)),hd.saved j l u]

private theorem resume {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {f : State} {n j : Nat} (hf : Tallied e m a n j f)
    (p : BitVec 64) (pc : (f.setPC p).pc = pcAt e 7) :
    Ready e m a (n+1) j (f.setPC p) :=
  ⟨hf.code,hf.running,pc,hf.done,hf.sp,hf.fp,hf.source,hf.counter,hf.saved,hf.read,hf.write⟩

private theorem repeatOrReturn {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {d : State} {n left : Nat}
    (hd : Bumped e m a n (left+1) d) (le : n+(left+1) = count a)
    (ih : ∀ j, left = j+1 → ∀ {b}, Ready e m a (n+1) (j+1) b → Runs e m a b (loopLog e a (n+1) (j+1))) :
    Runs e m a d (quiet e 10 :: quiet e 11 :: loopLog e a (n+1) left) := by
    obtain ⟨f,hf,tf⟩ := decrement ha hd
    have pcf := hf.pcEq
    have cnt := hf.counter
    have code := hf.code
    have done := hf.done
    let delta := (-16 : BitVec 64)
    let g := if addr left = 0 then f.advancePC else f.setPC (f.pc+delta)
    have br : e.prog.evalInst (.cbz .W64 true (r 9) delta) f = g := by
      change f.readReg64 (r 9) = _ at cnt
      simp [Program.evalInst,execInstWithSvc,State.readReg,cnt,g,beq_iff_eq,ne_eq,ite_not]
    have t3 : Fragment e f g (quiet e 11) :=
      one (s := f) ha.1 (op _ ⟨11,by decide⟩) code hf.running pcf rfl rfl br
        (Event.mk.injEq .. |>.mpr ⟨pcf,hf.sp,rfl,rfl⟩)

    suffices run : Runs e m a g (loopLog e a (n+1) left) by
      obtain ⟨z,w,post⟩ := run
      exact ⟨z,tf _ _ (t3 _ _ w),post⟩

    have saved := hf.saved
    cases left with
    | zero =>
      unfold g
      rw [ite_eq_left (show addr 0 = 0 from rfl),loopLog]
      have pos : f.advancePC.pc = pcAt e 12 := advancePcAt pcf
      rw [show n+1 = count a by omega] at done
      have result : Post m a 0 f.mem.read8 := after he done
      exact finish ha (c := f.advancePC) hf.running pos code hf.sp hf.fp
        (fun k l u => by rw [getNext];exact saved k l u) 0
        (op _ ⟨12,by decide⟩) (op _ ⟨13,by decide⟩) result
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

    obtain ⟨d,hd,go⟩ := moveWord he ha h0 hi
    apply go
    exact repeatOrReturn he ha hd le ih
  exact rest


private def tailLog (e : Env) (a : Args) :=
  if total a = 0 then [quiet e 12,quiet e 13]
  else quiet e 5 :: quiet e 6 :: loopLog e a 0 (count a)

private def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.amount :: quiet e 1 :: (if a.size = 0 then [quiet e 12,quiet e 13]
    else quiet e 2 :: writeLog e 3 a.amount :: quiet e 4 :: tailLog e a)

private theorem testEmpty {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {s : State} {i n : Nat} (off : BitVec 64)
    (code : e.prog.CodeLoaded s.mem) (pc : s.pc = pcAt e i) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (h : get s 9 = addr n) (hn : n < 2^64)
    (enc : Enc a.preset i (.cbz .W64 false (r 9) off)) :
    Fragment e s (if n = 0 then s.setPC (s.pc+off) else s.advancePC) (quiet e i) := by
  apply one (s := s) ha.1 enc code run pc rfl rfl
  · have eq : addr n = 0#64 ↔ n = 0 := by
      rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn];rfl
    change s.readReg64 (r 9) = _ at h
    simp [Program.evalInst,execInstWithSvc,State.readReg,h,beq_iff_eq,eq]
  · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩

private structure ReadyBefore (e : Env) (m : Lantern.Reference.Memory) (a : Args) (u : State) : Prop where
  pc : u.pc = pcAt e 4
  code : e.prog.CodeLoaded u.mem
  run : u.status = .Running
  sp : u.sp = e.state.sp
  fp : floatingState u = floatingState e.state
  len : get u 9 = addr (total a)
  base : get u 0 = addr a.list
  done : Progress m a u.mem.read8 0
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get u j = get e.state j
  read : ∀ q, Readable a q → u.mem.canRead q 1 = true
  write : ∀ q, Writable a q → u.mem.canWrite q 1 = true

private theorem dispatch {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {u : State} (h : ReadyBefore e m a u) :
    Runs e m a u (quiet e 4 :: tailLog e a) := by
  have b := bounds he
  have test := testEmpty ha 32 h.code h.pc h.run h.sp h.len (by omega) (op _ ⟨4,by decide⟩)
  unfold tailLog
  split
  next hz =>
    rw [ite_eq_left hz] at test
    have post : Post m a 0 u.mem.read8 := by
      apply after he;rw [show count a = 0 by unfold count;rw [hz]];exact h.done
    obtain ⟨t,w,ok⟩ := finish (k := 12) ha (c := u.setPC (u.pc+32)) h.run (pcForward h.pc 32 (by decide))
      h.code h.sp h.fp (fun j l r => by rw [regPC];exact h.saved j l r) 0
      (op _ ⟨12,by decide⟩) (op _ ⟨13,by decide⟩) post
    exact ⟨t,test _ _ w,ok⟩
  next nz =>
    rw [ite_eq_right nz] at test
    let v := u.advancePC
    have pv : v.pc = pcAt e 5 := advancePcAt h.pc
    let x := (put v 10 (addr 11)).advancePC
    have f5 : Fragment e v x (quiet e 5) :=
      one (s := v) ha.1 (op _ ⟨5,by decide⟩) h.code h.run pv rfl rfl
        (movZStep _ _ 10 11) (Event.mk.injEq .. |>.mpr ⟨pv,h.sp,rfl,rfl⟩)
    have px : x.pc = pcAt e 6 := advancePcAt (s := put v 10 _) pv
    let y := (put x 9 (addr (count a))).advancePC
    have f6 : Fragment e x y (quiet e 6) := by
      apply one (s := x) (op := product) ha.1 (op _ ⟨6,by decide⟩) h.code h.run px rfl rfl
      · rw [productStep];unfold y
        simp (config := {decide := true}) only [x,v,getNext,getPutOther,getPutSame,h.len,← BitVec.ofNat_mul];rfl
      · exact Event.mk.injEq .. |>.mpr ⟨px,h.sp,rfl,rfl⟩
    have ready : Ready e m a 0 (count a) y := by
      refine ⟨h.code,h.run,advancePcAt (s := put x 9 _) px,h.done,h.sp,h.fp,?_,?_,?_,h.read,h.write⟩
      · simp (config := {decide := true}) only [y,x,v,getNext,getPutOther,h.base,dst,Nat.zero_mul,Nat.add_zero]
      · simp (config := {decide := true}) only [y,getNext,getPutSame]
      · intro j lo up
        simp only [y,x,v,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),h.saved j lo up]
    obtain ⟨j,eq⟩ : ∃ j, count a = j+1 := ⟨count a-1,by unfold count;omega⟩
    rw [eq] at ready ⊢
    obtain ⟨t,w,ok⟩ := loop he ha ready (by omega)
    exact ⟨t,test _ _ (f5 _ _ (f6 _ _ w)),ok⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc


  have base : get s0 0 = addr a.list := ha.2.argRegs 0 (by simp [argsList])
  have amt : get s0 1 = addr a.amount := ha.2.argRegs 1 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have b := bounds he
  let s1 := (put s0 9 (addr a.size)).advancePC
  have t0 : Fragment e s0 s1 (readLog e 0 a.amount) :=
    loadWord (s := s0) (d := 9) (b := 1) (off := 0)
      ha.1 ha.2.loaded ha.2.running rfl pc0 (op _ ⟨0,by decide⟩)
      (by rw [amt];exact BitVec.add_zero _) (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
        (.inl (cwWithin he.amountFit (by decide : 0+8 ≤ 8) hj)))) (by rw [mem,he.sizeEq])
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 9 _) pc0
  have size : get s1 9 = addr a.size := by simp (config := {decide := true}) only [s1,getNext,getPutSame]
  have t1 := testEmpty (s := s1) ha 44 ha.2.loaded pc1 ha.2.running rfl size (by omega) (op _ ⟨1,by decide⟩)
  unfold footprint
  split
  next hz =>
    rw [ite_eq_left hz] at t1
    have post : Post m a 0 s1.mem.read8 := by change Post m a 0 s0.mem.read8;rw [mem];exact after he (empty he hz)
    obtain ⟨t,w,ok⟩ := finish (k := 12) ha (c := s1.setPC (s1.pc+44)) ha.2.running (pcForward pc1 44 (by decide))
      ha.2.loaded rfl rfl (fun j l r => by
        simp only [s1,regPC,getNext,getPutOther _ _ _ _ (apartReg l r (by decide : 9 < 18)),s0])
      0 (op _ ⟨12,by decide⟩) (op _ ⟨13,by decide⟩) post
    exact ⟨t,t0 _ _ (t1 _ _ w),ok⟩
  next nz =>
    rw [ite_eq_right nz] at t1
    let s2 := s1.advancePC
    have pc2 : s2.pc = pcAt e 2 := advancePcAt pc1
    let s3 := (put s2 9 (addr (total a))).advancePC
    have t2 : Fragment e s2 s3 (quiet e 2) := by
      apply one (s := s2) (op := immOp .SUB 9 9 1) ha.1 (op _ ⟨2,by decide⟩)
        ha.2.loaded ha.2.running pc2 rfl rfl
      · have eq : addr a.size - addr 1 = addr (total a) := by
          rw [BitVec.sub_eq_iff_eq_add,← BitVec.ofNat_add,show total a+1 = a.size by unfold total;omega]
        rw [predStep,show get s2 9 = addr a.size from size,show (1 : BitVec 64) = addr 1 from rfl,eq]
      · exact Event.mk.injEq .. |>.mpr ⟨pc2,rfl,rfl,rfl⟩
    have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := put s2 9 _) pc2
    have ptr : get s3 1 + addr 0 = addr a.amount := by
      simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,amt];exact BitVec.add_zero _
    have value : get s3 9 = addr (total a) := by simp (config := {decide := true}) only [s3,getNext,getPutSame]
    have write := fun q hq => (ha.2.writePerm q hq).2
    obtain ⟨t3,code,w⟩ := emit (b := s3) ha ha.2.loaded ha.2.running rfl 3 (r 9) 1 0 a.amount (total a)
      pc3 (op _ ⟨3,by decide⟩) ptr value (by omega) he.amountFit write (fun _ h => .inl h)
    let buf := s0.mem.write64 (addr a.amount) (addr (total a))
    let s4 := (s3.setMem buf).advancePC
    have w0 : Write m a.amount (total a) buf.read8 := by rw [← mem];exact w
    obtain ⟨rd,wr⟩ := permission (b := s0.mem) (a := a) (addr a.amount) (addr (total a)) ha.2.readPerm write
    have ready : ReadyBefore e m a s4 := by
      refine ⟨advancePcAt (s := s3.setMem buf) pc3,code,ha.2.running,rfl,rfl,value,?_,start w0,?_,rd,wr⟩
      · simp (config := {decide := true}) only [s4,s3,s2,s1,memGet,getNext,getPutOther,base]
      · intro j l r
        simp only [s4,s3,s2,s1,memGet,getNext,getPutOther _ _ _ _ (apartReg l r (by decide : 9 < 18)),s0]
    obtain ⟨t,w,ok⟩ := dispatch he ha ready
    exact ⟨t,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ w))),ok⟩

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



private theorem loopSafe (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (n left : Nat) (le : n+left = count a) :
    Safe e a (loopLog e a n left) (2+5*left) := by
  induction left generalizing n with
  | zero => rw [loopLog];exact ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  | succ j ih =>
    rw [loopLog]
    have b := bounds he
    have h := (((ih (n+1) (by omega)).skip 11).skip 10).skip 9
    have t := h.store 8 _ (accessWrite he (by omega : n < count a))
    exact (t.load 7 _ (accessRead he (by omega : n < count a))).extendFuel (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have rd : Access a false (addr a.amount) :=
    fun _ hj => Or.inl (cwWithin he.amountFit (by decide : 0+8 ≤ 8) hj)
  have wr : Access a true (addr a.amount) :=
    fun _ hj => Or.inl (cwWithin he.amountFit (by decide : 0+8 ≤ 8) hj)
  have tail : Safe e a (tailLog e a) (4+5*count a) := by
    unfold tailLog
    split
    · exact ⟨by simp [quiet],rfl,by simp [quiet],by simp <;> omega⟩
    · exact (((loopSafe e he 0 (count a) (Nat.zero_add _)).skip 6).skip 5).extendFuel (by omega)
  unfold footprint
  split
  · have done : Safe e a [quiet e 12,quiet e 13] 2 := ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
    exact ((done.skip 1).load 0 _ rd).extendFuel (by unfold stepBound;omega)
  · have t := (((tail.skip 4).store 3 _ wr).skip 2).skip 1
    exact (t.load 0 _ rd).extendFuel (by unfold stepBound;omega)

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
      simp only [readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace := Lantern.Reference.NodeEth1BlockDrop.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)


private def sampleArgs : Args := ⟨.minimal, 0x2200000, 0x2100000, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 56 then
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
  textBytes := 56
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 56 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 56),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 56 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 56 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 56))]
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
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 56) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000) at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000) at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.NodeEth1BlockDrop
