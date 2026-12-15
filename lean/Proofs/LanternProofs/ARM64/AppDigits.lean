import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppDigits
import LanternModels.ARM64.lantern_app_digitsImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppDigits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppDigits
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 5+8*count a
abbrev words (_p : Preset) := lantern_app_digits.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op




private abbrev divOp (d : Nat) : Instr := .dataProc2 .W64 .UDIV (r d) (r 9) (r 10)
private abbrev remOp : Instr := .dataProc3 .W64 .MSUB (r 15) (r 14) (r 10) (r 9)
private abbrev storeByte : Instr := .str .B8 (r 15) (.Offset (r 0) 0)
private abbrev instruction (i : Nat) : Instr := (#[
  loadOff 9 0 0, loadOff 12 1 0, movZ 10 10, divOp 14, remOp,
  immOp .ADD 15 15 48, immOp .SUB 12 12 1, regOp .ADD (r 0) (r 2) (r 12),
  storeByte, immOp .ADD 9 14 0, .cbz .W64 true (r 12) (-28),movZ 0 0,retInst] : Array Instr)[i]!

private theorem op (p : Preset) (i : Fin 13) : Enc p i.val (instruction i.val) := by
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
    (h : get s 15 = v) (hc : s.mem.canWrite (get s 0) 1 = true) :
    p.evalInst storeByte s = (s.setMem (s.mem.write8 (get s 0) (v.setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 0#5)) 1 = true at hc
  change s.readReg64 (.gpr 15#5) = _ at h
  simp [Program.evalInst,storeByte,execInstWithSvc,execStr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,argReg,hc,h,show s.mem.canWrite (s.readReg64 (.gpr 0#5)) 1 = true from hc]
  <;> rfl

def octetLog (e : Env) (i : Nat) (w : Bool) (p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨w,addr p,1⟩],none⟩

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


def loopLog (e : Env) (a : Args) : Nat → List Event
  | 0 => [quiet e 11,quiet e 12]
  | n+1 => quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 ::
      octetLog e 8 true (dst a+n) :: quiet e 9 :: quiet e 10 :: loopLog e a n

private structure Row (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n v : Nat) (s : State) (k : Nat) : Prop where
  atPC : At e a s k
  number : get s 9 = addr v
  ten : get s 10 = 10
  out : get s 2 = addr (dst a)
  left : get s 12 = addr n
  done : Progress m a s.mem.read8 n

private theorem At.memNext (h : At e a s k) (buf : Arm64.Memory) (code : e.prog.CodeLoaded buf)
    (read : ∀ q, Readable a q → buf.canRead q 1 = true)
    (write : ∀ q, Writable a q → buf.canWrite q 1 = true) :
    At e a (s.setMem buf).advancePC (k+1) := by
  refine ⟨advancePcAt (s := s.setMem buf) h.pc,code,h.run,h.sp,h.fp,?_,read,write⟩
  intro j l u
  simp only [getNext,memGet,h.saved j l u]


private theorem emitLoop (he : Entry m a) (ha : admitted e m a) {n v : Nat}
    (h : Row e m a n v s 3) (pref : Prefix a n v) (pos : 0 < n) :
    Runs e m a s (loopLog e a n) := by
  induction n generalizing v s with
  | zero => omega
  | succ n ih =>
    have H3 := h.atPC
    have b := bounds he
    have le := pref.le
    have hv := pref.bound
    let s4 := (put s 14 (addr (v/10))).advancePC
    have f3 : Fragment e s s4 (quiet e 3) := by
      apply one (op := divOp 14) ha.1 (op _ ⟨3,by decide⟩) H3.code H3.run H3.pc rfl rfl
      · rw [divStep,h.number,h.ten];change (put s 14 (addr v / addr 10)).advancePC = _;rw [divTen v hv]
      · exact Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩
    have H4 : At e a s4 4 := H3.putNext _ _ (by decide)
    let s5 := (put s4 15 (addr (v%10))).advancePC
    have f4 : Fragment e s4 s5 (quiet e 4) := by
      apply one (op := remOp) ha.1 (op _ ⟨4,by decide⟩) H4.code H4.run H4.pc rfl rfl
      · rw [remStep]
        simp (config := {decide := true}) only [s4,s5,getNext,getPutOther,getPutSame,h.ten,h.number]
        rw [show (10 : BitVec 64) = addr 10 from rfl,remainder]
      · exact Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩
    have H5 : At e a s5 5 := H4.putNext _ _ (by decide)
    let s6 := (put s5 15 (addr (v%10+48))).advancePC
    have f5 : Fragment e s5 s6 (quiet e 5) := by
      apply one (op := immOp .ADD 15 15 48) ha.1 (op _ ⟨5,by decide⟩) H5.code H5.run H5.pc rfl rfl
      · rw [stepPtr,show get s5 15 = addr (v%10) by simp [s5,getNext,getPutSame]]
        unfold s6 addr;rw [BitVec.ofNat_add];rfl
      · exact Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩
    have H6 : At e a s6 6 := H5.putNext _ _ (by decide)
    let s7 := (put s6 12 (addr (n))).advancePC
    have f6 : Fragment e s6 s7 (quiet e 6) := by
      apply one (op := immOp .SUB 12 12 1) ha.1 (op _ ⟨6,by decide⟩) H6.code H6.run H6.pc rfl rfl
      · rw [predStep,show get s6 12 = addr (n+1) by simp (config := {decide := true}) only [s6,s5,s4,h.left,getNext,getPutOther]]
        unfold s7 addr;rw [BitVec.ofNat_add];exact congrArg (fun x => (put s6 12 x).advancePC) (BitVec.add_sub_cancel _ _)
      · exact Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩
    have H7 : At e a s7 7 := H6.putNext _ _ (by decide)
    let s8 := (put s7 0 (addr (dst a+n))).advancePC
    have f7 : Fragment e s7 s8 (quiet e 7) := by
      apply one (op := regOp .ADD (r 0) (r 2) (r 12)) ha.1 (op _ ⟨7,by decide⟩) H7.code H7.run H7.pc rfl rfl
      · rw [addRegStep]
        simp (config := {decide := true}) only [s8,s7,s6,s5,s4,h.out,← BitVec.ofNat_add,getNext,getPutOther,getPutSame]
      · exact Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩
    have H8 : At e a s8 8 := H7.putNext _ _ (by decide)
    have loc : get s8 0 = addr (dst a+n) := by simp (config := {decide := true}) only [s8,getNext,getPutSame]
    have hw : Writable a (addr (dst a+n)) := inRange (b := dst a) (n := count a) b.1 le
    let val := digit a.num (count a) n
    let buf := s8.mem.write8 (addr (dst a+n)) val
    let s9 := (s8.setMem buf).advancePC
    have f8 : Fragment e s8 s9 (octetLog e 8 true (dst a+n)) := by
      apply one (op := storeByte) ha.1 (op _ ⟨8,by decide⟩) H8.code H8.run H8.pc rfl rfl
      · have hc : s8.mem.canWrite (get s8 0) 1 = true := by rw [loc];exact H8.write _ hw
        rw [byteStep _ _ (addr (v%10+48)) (by simp (config := {decide := true}) only [s8,s7,s6,getNext,getPutSame,getPutOther]) hc,loc,pref.last]
      · exact Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,congrArg (fun p => [DataAccess.mk true p 1]) ((BitVec.add_zero _).trans loc),rfl⟩
    have code : e.prog.CodeLoaded buf :=
      codeAfterByte ha.1 (by unfold Fits;omega) val (fun p hp => ha.2.dataApart p
        (by change Within (dst a) (count a) p;unfold Within at *;omega)) H8.code
    obtain ⟨rd,wr⟩ := bytePerm (addr (dst a+n)) val H8.read H8.write
    have H9 : At e a s9 9 := H8.memNext buf code rd wr
    have done : Progress m a s9.mem.read8 n :=
      advance he h.done (by omega) (read8_write8_eq _ _ _) (fun _ h => read8_write8_ne _ _ h)
    have num : get s9 14 = addr (v/10) := by
      simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,memGet,getNext,getPutSame,getPutOther]
    let s10 := (put s9 9 (addr (v/10))).advancePC
    have f9 : Fragment e s9 s10 (quiet e 9) := by
      apply one (op := immOp .ADD 9 14 0) ha.1 (op _ ⟨9,by decide⟩) H9.code H9.run H9.pc rfl rfl
      · rw [stepPtr,num,show (0 : BitVec 12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]
      · exact Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩
    have H10 : At e a s10 10 := H9.putNext _ _ (by decide)
    have cur : get s10 12 = addr n := by
      simp (config := {decide := true}) only [s10,s9,s8,s7,memGet,getNext,getPutOther,getPutSame]
    have f10 := countdown ha H10 12 3 (-28) (op _ ⟨10,by decide⟩) (by decide) n (by omega) cur
    let j := if n = 0 then 11 else 3
    let t := s10.setPC (pcAt e j)
    have Ht : At e a t j := H10.jump _
    suffices rest : Runs e m a t (loopLog e a n) by
      obtain ⟨f,w,ok⟩ := rest
      rw [loopLog]
      exact ⟨f,f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ w))))))),ok⟩
    by_cases z : n = 0
    · rw [z] at done ⊢
      have eq : j = 11 := ite_eq_left z
      rw [eq] at Ht
      exact finish ha Ht.run Ht.pc Ht.code Ht.sp Ht.fp Ht.saved 0 (op _ ⟨11,by decide⟩)
        (op _ ⟨12,by decide⟩) (after he done)
    · have eq : j = 3 := ite_eq_right z
      rw [eq] at Ht
      apply ih _ pref.next (by omega)
      refine ⟨Ht,?_,?_,?_,?_,done⟩
      all_goals simp (config := {decide := true}) only [t,regPC,s10,s9,s8,s7,s6,s5,s4,memGet,getNext,getPutSame,getPutOther,h.ten,h.out]

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.value :: readLog e 1 a.len :: quiet e 2 :: loopLog e a (count a)

private theorem numberLoad (he : Entry m a) (ha : admitted e m a) (h : At e a s k)
    (enc : Enc a.preset k (loadOff 9 0 0)) (loc : get s 0 = addr a.value) (mem : s.mem.read8 = m) :
    Fragment e s (put s 9 (addr a.num)).advancePC (readLog e k a.value) :=
  loadWord (d := 9) (b := 0) (off := 0) ha.1 h.code h.run h.sp h.pc enc
    (by rw [loc];exact BitVec.add_zero _) (canRead8_of_canRead1 _ _ (fun _ hj => h.read _
      (.inl (cwWithin he.valueFit (by decide : 0+8 ≤ 8) hj)))) (by rw [mem,he.numEq])

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩
  have src : get s0 0 = addr a.value := ha.2.argRegs 0 (by simp [argsList])
  have line : get s0 1 = addr a.len := ha.2.argRegs 1 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  let s1 := (put s0 9 (addr a.num)).advancePC
  have f0 := numberLoad he ha H0 (op _ ⟨0,by decide⟩) src mem
  have H1 : At e a s1 1 := H0.putNext _ _ (by decide)
  let s2 := (put s1 12 (addr a.size)).advancePC
  have f1 : Fragment e s1 s2 (readLog e 1 a.len) :=
    loadWord (d := 12) (b := 1) (off := 0) ha.1 H1.code H1.run H1.sp H1.pc (op _ ⟨1,by decide⟩)
      (by simp (config := {decide := true}) only [s1,getNext,getPutOther,line];exact BitVec.add_zero _)
      (canRead8_of_canRead1 _ _ (fun _ hj => H1.read _
        (.inr (cwWithin he.lenFit (by decide : 0+8 ≤ 8) hj)))) (by rw [← he.sizeEq,← mem];rfl)
  have H2 : At e a s2 2 := H1.putNext _ _ (by decide)
  let s3 := (put s2 10 (addr 10)).advancePC
  have f2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (op := movZ 10 10) ha.1 (op _ ⟨2,by decide⟩) H2.code H2.run H2.pc rfl rfl
    · exact movZStep _ _ 10 10
    · exact Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩
  have H3 : At e a s3 3 := H2.putNext _ _ (by decide)
  have out : get s0 2 = addr (dst a) := ha.2.argRegs 2 (by simp [argsList])
  have run : Runs e m a s3 (loopLog e a (count a)) := by
    apply emitLoop he ha _ (first he) he.positive
    refine ⟨H3,?_,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutSame,getPutOther]
    · simp only [s3,getNext,getPutSame];rfl
    · simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,out]
    · simp (config := {decide := true}) only [s3,s2,getNext,getPutOther,getPutSame,count]
    · change Progress m a s0.mem.read8 _
      rw [mem];exact start _ _
  obtain ⟨f,w,ok⟩ := run
  exact ⟨f,f0 _ _ (f1 _ _ (f2 _ _ w)),ok⟩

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


private theorem loopSafe (e : Env) (he : Entry m a) (n : Nat) (le : n ≤ count a) :
    Safe e a (loopLog e a n) (2+8*n) := by
  induction n with
  | zero => rw [loopLog];exact ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  | succ n ih =>
    rw [loopLog]
    have h := ((ih (by omega)).skip 10).skip 9
    have hw : Writable a (addr (dst a+n)) := inRange (n := count a) (bounds he).1 le
    have b := (((h.byte 8 _ true hw).skip 7).skip 6).skip 5
    exact ((b.skip 4).skip 3).extendFuel (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have num : Access a false (addr a.value) :=
    fun _ hj => .inl (cwWithin he.valueFit (by decide : 0+8 ≤ 8) hj)
  have len : Access a false (addr a.len) :=
    fun _ hj => .inr (cwWithin he.lenFit (by decide : 0+8 ≤ 8) hj)
  have h := ((loopSafe e he (count a) (Nat.le_refl _)).skip 2).load 1 _ len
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

abbrev ControlTrace := Lantern.Reference.AppDigits.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)


private def sampleArgs : Args := ⟨.minimal, 0x2100000, 0x2200000, 0x2300000, 0, 1⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 := if p = 0x2200000 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 52 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.value)).write 1 (addr sampleArgs.len)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 52
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 52 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 52),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 52 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 52 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 52))]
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
      change (0x2300000 ≤ q.toNat ∧ q.toNat < 0x2300001) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 52) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      exact (samplePerm q (by omega)).1
    · intro q hq
      change (0x2300000 ≤ q.toNat ∧ q.toNat < 0x2300001) at hq
      exact samplePerm q (by omega)

end Lantern.ARM64.AppDigits
