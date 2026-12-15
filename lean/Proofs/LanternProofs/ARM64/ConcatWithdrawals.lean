import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ConcatWithdrawals
import LanternModels.ARM64.lantern_concat_withdrawalsImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.ConcatWithdrawals

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ConcatWithdrawals
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_m : Lantern.Reference.Memory) (a : Args) := 16+16*total a

def words (p : Preset) := match p with
  | .mainnet => lantern_concat_withdrawals.words0
  | .minimal => lantern_concat_withdrawals.words1

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op


abbrev entryPC (side : Bool) : Nat := if side then 30 else 11

private abbrev headOp (p : Preset) (i : Nat) : Instr := (#[
  movZ 9 (BitVec.ofNat 16 (room p)),publish (r 9) 2 0,
  movZ 9 24,publish (r 9) 2 8,loadOff 11 0 16,loadOff 10 1 16,
  regOp .ADD (r 9) (r 11) (r 10),publish (r 9) 2 16,immOp .ADD 12 2 24,
  immOp .ADD 13 0 24,.cbz .W64 false (r 11) 68] : Array Instr)[i]!

private abbrev tailOp (i : Nat) : Instr := (#[
  immOp .ADD 13 13 48,immOp .ADD 12 12 48,immOp .SUB 11 11 1,
  .cbz .W64 true (r 11) (-60)] : Array Instr)[i]!

private theorem initAt (p : Preset) (i : Fin 11) : Enc p i.val (headOp p i.val) := by
  cases p <;> decide +revert

private theorem midAt (p : Preset) :
    Enc p 27 (loadOff 11 1 16) ∧ Enc p 28 (immOp .ADD 13 1 24) ∧
    Enc p 29 (.cbz .W64 false (r 11) 68) ∧ Enc p 46 (movZ 0 0) ∧ Enc p 47 retInst := by
  cases p <;> decide

private theorem tailAt (p : Preset) (side : Bool) (i : Fin 4) :
    Enc p (entryPC side+12+i.val) (tailOp i.val) := by
  cases p <;> cases side <;> decide +revert

private theorem pairAt (p : Preset) (side : Bool) (i : Fin 6) :
    Enc p (entryPC side+2*i.val) (loadOff 14 13 (addr (8*i.val))) ∧
    Enc p (entryPC side+2*i.val+1) (publish (r 14) 12 (addr (8*i.val))) := by
  cases p <;> cases side <;> decide +revert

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

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (side : Bool) (n i pc left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e pc
  copied : Copied m a s.mem.read8 side (n+i)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  base : get s 13 = addr (src a side+n)
  out : get s 12 = addr (dst a side+n)
  counter : get s 11 = addr left
  extra : get s 1 = addr a.extra
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private theorem pair {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {side : Bool} (ha : admitted e m a) {s : State} {n i pc left : Nat} (h : Ready e m a side n i pc left s)
    (le : n+i+8 ≤ span a side)
    (op : Enc a.preset pc (loadOff 14 13 (addr i)))
    (op' : Enc a.preset (pc+1) (publish (r 14) 12 (addr i))) :
    ∃ b, Ready e m a side n (i+8) (pc+2) left b ∧ ∀ l, Runs e m a b l →
      Runs e m a s (readLog e pc (src a side+(n+i)) :: writeLog e (pc+1) (dst a side+(n+i)) :: l) := by
  have loc : get s 13 + addr (i) = addr (src a side+(n+i)) := by
    rw [h.base,← BitVec.ofNat_add,Nat.add_assoc]
  have access : s.mem.canRead (get s 13 + addr (i)) 8 = true := by
    rw [loc]
    have hf := (inputs he side).fits
    have hs := (inputs he side).extent
    apply canRead8_of_canRead1
    intro j hj
    apply h.read
    apply readable a side
    unfold src
    rw [Nat.add_assoc]
    apply addr_within_sub hf _ hj
    unfold span at le
    omega
  have word : s.mem.read64 (addr (src a side+(n+i))) = addr (u64At m (src a side+(n+i))) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),dataWord he h.copied le,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetBalanceAfterWithdrawals.u64At_lt _ _)]
  let val := addr (u64At m (src a side+(n+i)))
  let t := (put s 14 val).advancePC
  have load : Fragment e s t (readLog e pc (src a side+(n+i))) := by
    apply one ha.1 op h.code h.running h.pcEq
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ access,loc,word]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pcEq,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  have ptr : get t 12 + addr i = addr (dst a side+(n+i)) := by
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.out,← BitVec.ofNat_add,Nat.add_assoc]
  have vt : get t 14 = val := by simp (config := {decide := true}) only [t,getNext,getPutSame]
  have pc1 : t.pc = pcAt e (pc+1) := advancePcAt (s := put s 14 _) h.pcEq
  obtain ⟨store,code,w⟩ := emit ha (b := t) h.code h.running h.sp (pc+1) (r 14) 12 i
    (dst a side+(n+i)) (u64At m (src a side+(n+i))) pc1 op' ptr vt (GetBalanceAfterWithdrawals.u64At_lt _ _)
    (by have := bounds he;have := outs he side;unfold Fits;omega) h.write (allow he le)
  let b := (t.setMem (t.mem.write64 (addr (dst a side+(n+i))) val)).advancePC
  have base : get t 13 = get s 13 := by simp (config := {decide := true}) only [t,getNext,getPutOther]
  have out : get t 12 = get s 12 := by simp (config := {decide := true}) only [t,getNext,getPutOther]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get t k = get e.state k := by
    simp only [t,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 14 < 18))]
    exact h.saved k lo up
  refine ⟨b,⟨code,h.running,advancePcAt (s := t.setMem _) pc1,extend he h.copied le w,h.sp,h.fp,
    base.trans h.base,out.trans h.out,?_,?_,saved,?_,?_⟩,fun _ tail => ?_⟩
  · change get t 11 = _
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.counter]
  · change get t 1 = _
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.extra]
  · intro q hq
    change (s.mem.write64 (addr (dst a side+(n+i))) val).canRead q 1 = true
    have hp := h.read q hq
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] at hp ⊢
    exact ⟨hp.1,isLazyFree_write64_false _ _ _ _ hp.2⟩
  · intro q hq
    change (s.mem.write64 (addr (dst a side+(n+i))) val).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using h.write q hq
  · obtain ⟨f,walk,post⟩ := tail
    exact ⟨f,load _ _ (store _ _ walk),post⟩



def rowLog (e : Env) (a : Args) (side : Bool) (n : Nat) (l : List Event) : List Event :=
  readLog e (entryPC side+0) (src a side+(n+0)) ::
  writeLog e (entryPC side+1) (dst a side+(n+0)) ::
  readLog e (entryPC side+2) (src a side+(n+8)) ::
  writeLog e (entryPC side+3) (dst a side+(n+8)) ::
  readLog e (entryPC side+4) (src a side+(n+16)) ::
  writeLog e (entryPC side+5) (dst a side+(n+16)) ::
  readLog e (entryPC side+6) (src a side+(n+24)) ::
  writeLog e (entryPC side+7) (dst a side+(n+24)) ::
  readLog e (entryPC side+8) (src a side+(n+32)) ::
  writeLog e (entryPC side+9) (dst a side+(n+32)) ::
  readLog e (entryPC side+10) (src a side+(n+40)) ::
  writeLog e (entryPC side+11) (dst a side+(n+40)) ::
  l

def loopLog (e : Env) (a : Args) (side : Bool) (tail : List Event) : Nat → Nat → List Event
  | _,0 => tail
  | n,left+1 => rowLog e a side n (quiet e (entryPC side+12) :: quiet e (entryPC side+13) ::
      quiet e (entryPC side+14) :: quiet e (entryPC side+15) :: loopLog e a side tail (n+48) left)

private theorem row {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {side : Bool} {s0 : State} {n left : Nat}
    (h0 : Ready e m a side n 0 (entryPC side) left s0) (le : n+48 ≤ span a side) :
    ∃ b, Ready e m a side n 48 (entryPC side+12) left b ∧ ∀ l, Runs e m a b l →
      Runs e m a s0 (rowLog e a side n l) := by
  have op0 := pairAt a.preset side ⟨0,by decide⟩
  obtain ⟨s1,h1,t0⟩ := pair he ha h0 (by omega) op0.1 op0.2
  have op1 := pairAt a.preset side ⟨1,by decide⟩
  obtain ⟨s2,h2,t1⟩ := pair he ha h1 (by omega) op1.1 op1.2
  have op2 := pairAt a.preset side ⟨2,by decide⟩
  obtain ⟨s3,h3,t2⟩ := pair he ha h2 (by omega) op2.1 op2.2
  have op3 := pairAt a.preset side ⟨3,by decide⟩
  obtain ⟨s4,h4,t3⟩ := pair he ha h3 (by omega) op3.1 op3.2
  have op4 := pairAt a.preset side ⟨4,by decide⟩
  obtain ⟨s5,h5,t4⟩ := pair he ha h4 (by omega) op4.1 op4.2
  have op5 := pairAt a.preset side ⟨5,by decide⟩
  obtain ⟨s6,h6,t5⟩ := pair he ha h5 (by omega) op5.1 op5.2
  exact ⟨s6,h6,fun _ run => t0 _ (t1 _ (t2 _ (t3 _ (t4 _ (t5 _ run)))))⟩

private theorem stepPtr (p : Program) (s : State) (d b : Nat) (n : BitVec 12) :
    p.evalInst (immOp .ADD d b n) s = (put s d (get s b + n.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    addWithCarry64_false_res] <;> rfl

private theorem predStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1) true).1).advancePC = _
  rw [subResult]




private theorem regPC (s : State) (p : BitVec 64) (i : Nat) : get (s.setPC p) i = get s i := rfl

private theorem bump {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {side : Bool} {b : State} {n left : Nat}
    (hb : Ready e m a side n 48 (entryPC side+12) (left+1) b)
    (le : n+48+48*left = span a side) (tail : List Event)
    (next : ∀ b, Ready e m a side (span a side) 0 (entryPC side+16) 0 b → Runs e m a b tail)
    (ih : ∀ i, left = i+1 → ∀ {v}, Ready e m a side (n+48) 0 (entryPC side) (i+1) v →
      Runs e m a v (loopLog e a side tail (n+48) (i+1))) :
    Runs e m a b (quiet e (entryPC side+12) :: quiet e (entryPC side+13) ::
      quiet e (entryPC side+14) :: quiet e (entryPC side+15) :: loopLog e a side tail (n+48) left) := by
    let k := entryPC side+12
    let c := (put b 13 (addr (src a side+n) + addr 48)).advancePC
    have step0 := stepPtr e.prog b 13 13 48
    rw [hb.base] at step0
    have pcc : c.pc = pcAt e (k+1) := advancePcAt (s := put b 13 (addr (src a side+n) + addr 48)) hb.pcEq
    have t0 : Fragment e b c (quiet e k) :=
      one ha.1 (tailAt _ side ⟨0,by decide⟩) hb.code hb.running hb.pcEq rfl rfl step0
        (Event.mk.injEq .. |>.mpr ⟨hb.pcEq,hb.sp,rfl,rfl⟩)
    let d := (put c 12 (addr (dst a side+n) + addr 48)).advancePC
    have step1 := stepPtr e.prog c 12 12 48
    have eq1 : get c 12 = _ := (show get c 12 = get b 12 by
      simp (config := {decide := true}) only [c,getNext,getPutOther]).trans hb.out
    rw [eq1] at step1
    have pcd : d.pc = pcAt e (k+2) := advancePcAt (s := put c 12 (addr (dst a side+n) + addr 48)) pcc
    have t1 : Fragment e c d (quiet e (k+1)) :=
      one ha.1 (tailAt _ side ⟨1,by decide⟩) hb.code hb.running pcc rfl rfl step1
        (Event.mk.injEq .. |>.mpr ⟨pcc,hb.sp,rfl,rfl⟩)
    let f := (put d 11 (addr (left+1) - 1)).advancePC
    have step2 := predStep e.prog d
    have eq2 : get d 11 = _ := (show get d 11 = get b 11 by
      simp (config := {decide := true}) only [c,d,getNext,getPutOther]).trans hb.counter
    rw [eq2] at step2
    have pcf : f.pc = pcAt e (k+3) := advancePcAt (s := put d 11 (addr (left+1) - 1)) pcd
    have t2 : Fragment e d f (quiet e (k+2)) :=
      one ha.1 (tailAt _ side ⟨2,by decide⟩) hb.code hb.running pcd rfl rfl step2
        (Event.mk.injEq .. |>.mpr ⟨pcd,hb.sp,rfl,rfl⟩)

    have cnt : get f 11 = addr left := by
      simp only [f,getNext,getPutSame _ 11 _ (by decide),BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (addr left) 1
    let delta := (-60 : BitVec 64)
    let g := if addr left = 0 then f.advancePC else f.setPC (f.pc+delta)
    have br : e.prog.evalInst (.cbz .W64 true (r 11) delta) f = g := by
      change f.readReg64 (r 11) = _ at cnt
      simp [Program.evalInst,execInstWithSvc,State.readReg,cnt,g,beq_iff_eq,ne_eq,ite_not]
    have t3 : Fragment e f g (quiet e (k+3)) :=
      one ha.1 (tailAt _ side ⟨3,by decide⟩) hb.code hb.running pcf rfl rfl br
        (Event.mk.injEq .. |>.mpr ⟨pcf,hb.sp,rfl,rfl⟩)
    suffices run : Runs e m a g (loopLog e a side tail (n+48) left) by
      obtain ⟨z,w,post⟩ := run
      exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ w))),post⟩
    have saved (j : Nat) (l : 18 ≤ j) (u : j ≤ 30) : get f j = get e.state j := by
      simp only [f,d,c,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 13 < 18)),hb.saved j l u]

    have source : get f 13 = addr (src a side+(n+48)) := by
      simp (config := {decide := true}) only [f,d,c,getNext,getPutSame,getPutOther,← BitVec.ofNat_add,Nat.add_assoc]
    have out : get f 12 = addr (dst a side+(n+48)) := by
      simp (config := {decide := true}) only [f,d,getNext,getPutSame,getPutOther,← BitVec.ofNat_add,Nat.add_assoc]
    have extra : get f 1 = addr a.extra := by
      simp (config := {decide := true}) only [f,d,c,getNext,getPutOther,hb.extra]
    cases left with
    | zero =>
      apply next
      have hn : span a side = n+48 := by omega
      rw [hn]
      exact ⟨hb.code,hb.running,advancePcAt pcf,hb.copied,hb.sp,hb.fp,source,out,cnt,extra,saved,hb.read,hb.write⟩
    | succ j =>
      have nz : addr (j+1) ≠ 0 := by
        intro eq
        have := bounds he
        have hj := congrArg BitVec.toNat eq
        change (j+1) % 2^64 = 0 at hj
        unfold span count at le
        unfold total at *
        split at le <;> omega
      unfold g
      rw [ite_eq_right nz]
      apply ih j rfl
      refine ⟨hb.code,hb.running,pcForward pcf delta (by unfold delta k;cases side <;> decide),
        hb.copied,hb.sp,hb.fp,?_,?_,?_,?_,?_,hb.read,hb.write⟩
      · rw [regPC];exact source
      · rw [regPC];exact out
      · rw [regPC];exact cnt
      · rw [regPC];exact extra
      · intro j l u;rw [regPC];exact saved j l u

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {side : Bool} {s : State} {n left : Nat}
    (h : Ready e m a side n 0 (entryPC side) (left+1) s)
    (le : n + 48*(left+1) = span a side) (tail : List Event)
    (next : ∀ b, Ready e m a side (span a side) 0 (entryPC side+16) 0 b → Runs e m a b tail) :
    Runs e m a s (loopLog e a side tail n (left+1)) := by
  induction left generalizing s n with
  | _ =>
    rw [Nat.mul_succ] at le
    obtain ⟨b,hb,t⟩ := row he ha h (by omega)
    rw [loopLog]
    apply t
    apply bump he ha hb (by omega) tail next
    first
    | exact fun _ h => (Nat.succ_ne_zero _ h.symm).elim
    | rename_i i ih
      intro j eq b r
      cases eq
      exact ih r (by omega)

private theorem guard {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) (side : Bool) {s : State}
    (h : Ready e m a side 0 0 (entryPC side-1) (count a side) s) (tail : List Event)
    (next : ∀ b, Ready e m a side (span a side) 0 (entryPC side+16) 0 b → Runs e m a b tail) :
    Runs e m a s (quiet e (entryPC side-1) :: loopLog e a side tail 0 (count a side)) := by
  have op : Enc a.preset (entryPC side-1) (.cbz .W64 false (r 11) 68) := by
    cases side
    · exact initAt _ ⟨10,by decide⟩
    · exact (midAt _).2.2.1
  let b := if addr (count a side) = 0#64 then s.setPC (s.pc+68) else s.advancePC
  have reg := h.counter
  change s.readReg64 (r 11) = _ at reg
  have step : Fragment e s b (quiet e (entryPC side-1)) := by
    apply one ha.1 op h.code h.running h.pcEq rfl rfl
    · simp [Program.evalInst,execInstWithSvc,State.readReg,reg,beq_iff_eq,b]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pcEq,h.sp,rfl,rfl⟩
  suffices run : Runs e m a b (loopLog e a side tail 0 (count a side)) by
    obtain ⟨z,w,post⟩ := run
    exact ⟨z,step _ _ w,post⟩
  unfold b
  cases eq : count a side with
  | zero =>
    apply next
    rw [show span a side = 0 by simp [span,eq]]
    exact ⟨h.code,h.running,pcForward h.pcEq 68 (by cases side <;> decide),h.copied,h.sp,h.fp,
      h.base,h.out,h.counter.trans (congrArg addr eq),h.extra,h.saved,h.read,h.write⟩
  | succ j =>
    have nz : addr (j+1) ≠ 0#64 := by
      have := bounds he
      intro h
      have hn := congrArg BitVec.toNat h
      change (j+1) % 2^64 = 0 at hn
      unfold count at eq
      unfold total at *
      split at eq <;> omega
    rw [ite_eq_right nz]
    have pc := advancePcAt h.pcEq
    rw [show entryPC side-1+1 = entryPC side by cases side <;> decide] at pc
    exact loop he ha (s := s.advancePC) (side := side) (n := 0) (left := j) ⟨h.code,h.running,pc,h.copied,h.sp,h.fp,h.base,h.out,h.counter.trans (congrArg addr eq),
      h.extra,h.saved,h.read,h.write⟩ (by rw [Nat.zero_add,← eq];rfl) tail next


private theorem canCount {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {mem : Arm64.Memory} (read : ∀ q, Readable a q → mem.canRead q 1 = true) (side : Bool) :
    mem.canRead (addr (input a side+16)) 8 = true := by
  have := (inputs he side).extent
  apply canRead8_of_canRead1
  intro j hj
  exact read _ (readable a side _ (addr_within_sub (inputs he side).fits (by omega : 16+8 ≤ size a side) hj))

def secondLog (e : Env) (a : Args) :=
  readLog e 27 (a.extra+16) :: quiet e 28 :: quiet e 29 ::
  loopLog e a true [quiet e 46,quiet e 47] 0 a.second

private theorem second {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s : State} (h : Ready e m a false (span a false) 0 27 0 s) :
    Runs e m a s (secondLog e a) := by
  let b := (put s 11 (addr a.second)).advancePC
  have t : Fragment e s b (readLog e 27 (a.extra+16)) :=
    loadWord (d := 11) (b := 1) (off := 16) ha.1 h.code h.running h.sp h.pcEq (midAt _).1
      (by rw [h.extra];unfold addr;rw [BitVec.ofNat_add]) (canCount he h.read true) (countAgain he h.copied)
  have pc : b.pc = pcAt e 28 := advancePcAt (s := put s 11 _) h.pcEq
  let c := (put b 13 (addr (a.extra+24))).advancePC
  have u : Fragment e b c (quiet e 28) := by
    apply one (s := b) ha.1 (midAt _).2.1 h.code h.running pc rfl rfl
    · rw [stepPtr]
      simp (config := {decide := true}) only [b,c,getNext,getPutOther,h.extra,BitVec.ofNat_add]
      rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩
  have hc : Ready e m a true 0 0 29 a.second c := by
    refine ⟨h.code,h.running,advancePcAt (s := put b 13 _) pc,switch h.copied,h.sp,h.fp,
      ?_,?_,?_,?_,?_,h.read,h.write⟩
    · simp (config := {decide := true}) only [c,getNext,getPutSame];rfl
    · simp (config := {decide := true}) only [c,b,getNext,getPutOther,h.out];rfl
    · simp (config := {decide := true}) only [c,b,getNext,getPutOther,getPutSame]
    · simp (config := {decide := true}) only [c,b,getNext,getPutOther,h.extra]
    · intro j l r'
      simp only [c,b,getNext,getPutOther _ _ _ _ (apartReg l r' (by decide : 13 < 18)),
        getPutOther _ _ _ _ (apartReg l r' (by decide : 11 < 18)),h.saved j l r']
  obtain ⟨z,w,post⟩ := guard he ha true hc [quiet e 46,quiet e 47] (fun v hv =>
    finish ha (c := v) (k := 46) hv.running hv.pcEq hv.code hv.sp hv.fp hv.saved 0
      (midAt _).2.2.2.1 (midAt _).2.2.2.2 (after he hv.copied))
  exact ⟨z,t _ _ (u _ _ w),post⟩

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

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) : List Event :=
  quiet e 0 :: writeLog e 1 a.out :: quiet e 2 :: writeLog e 3 (a.out+8) ::
  readLog e 4 (a.prior+16) :: readLog e 5 (a.extra+16) :: quiet e 6 :: writeLog e 7 (a.out+16) ::
  quiet e 8 :: quiet e 9 :: quiet e 10 :: loopLog e a false (secondLog e a) 0 a.first

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc

  have prior : get s0 0 = addr a.prior := ha.2.argRegs 0 (by simp [argsList])
  have extra : get s0 1 = addr a.extra := ha.2.argRegs 1 (by simp [argsList])
  have out : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have read0 : ∀ q, Readable a q → s0.mem.canRead q 1 = true := ha.2.readPerm
  have write0 : ∀ q, Writable a q → s0.mem.canWrite q 1 = true := fun q h => (ha.2.writePerm q h).2
  have code0 : e.prog.CodeLoaded s0.mem := ha.2.loaded
  have bound := bounds he
  have headerRoom : 24 ≤ used a := Nat.le_add_right ..
  let s1 := (put s0 9 (addr (room a.preset))).advancePC
  have t0 : Fragment e s0 s1 (quiet e 0) := by
    apply one (s := s0) ha.1 (initAt _ ⟨0,by decide⟩) code0 ha.2.running pc0 rfl rfl
    · change e.prog.evalInst (movZ 9 (BitVec.ofNat 16 (room a.preset))) s0 = _
      rw [movZStep];unfold s1;generalize a.preset = v;cases v <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc0,rfl,rfl,rfl⟩
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 9 (addr (room a.preset))) pc0
  let s2 := (s1.setMem (s1.mem.write64 (addr (a.out+0)) (addr (room a.preset)))).advancePC
  obtain ⟨t1,code2,w2⟩ := emit ha (b := s1) code0 ha.2.running rfl 1 (r 9) 2 0
    (a.out+0) (room a.preset) pc1 (initAt _ ⟨1,by decide⟩)
    (by simp (config := {decide := true}) only [s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add]) (by change get s1 9 = _;simp (config := {decide := true}) only [s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add])
    (by omega) (by unfold Fits;omega) write0 (allowHeader a (by decide : 0+8 ≤ 24))
  obtain ⟨read2,write2⟩ := permission (addr (a.out+0)) (addr (room a.preset)) read0 write0
  have x : Write m a.out (room a.preset) s2.mem.read8 := by rw [← mem];exact w2
  have pc2 : s2.pc = pcAt e 2 := advancePcAt (s := s1.setMem (s1.mem.write64 (addr (a.out+0)) (addr (room a.preset)))) pc1
  let s3 := (put s2 9 (addr 24)).advancePC
  have t2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (s := s2) ha.1 (initAt _ ⟨2,by decide⟩) code2 ha.2.running pc2 rfl rfl
    · change e.prog.evalInst (movZ 9 24) s2 = _
      rw [movZStep];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc2,rfl,rfl,rfl⟩
  have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := put s2 9 (addr 24)) pc2
  let s4 := (s3.setMem (s3.mem.write64 (addr (a.out+8)) (addr 24))).advancePC
  obtain ⟨t3,code4,w4⟩ := emit ha (b := s3) code2 ha.2.running rfl 3 (r 9) 2 8
    (a.out+8) 24 pc3 (initAt _ ⟨3,by decide⟩)
    (by simp (config := {decide := true}) only [s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add]) (by change get s3 9 = _;simp (config := {decide := true}) only [s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add])
    (by omega) (by unfold Fits;omega) write2 (allowHeader a (by decide : 8+8 ≤ 24))
  obtain ⟨read4,write4⟩ := permission (addr (a.out+8)) (addr 24) read2 write2
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := s3.setMem (s3.mem.write64 (addr (a.out+8)) (addr 24))) pc3
  let s5 := (put s4 11 (addr a.first)).advancePC
  have t4 : Fragment e s4 s5 (readLog e 4 (a.prior+16)) :=
    loadWord (s := s4) (d := 11) (b := 0) (off := 16) ha.1 code4 ha.2.running rfl
      pc4 (initAt _ ⟨4,by decide⟩) (by simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add]) (canCount he read4 false) (countAfter he x w4 false)
  have pc5 : s5.pc = pcAt e 5 := advancePcAt (s := put s4 11 (addr a.first)) pc4
  let s6 := (put s5 10 (addr a.second)).advancePC
  have t5 : Fragment e s5 s6 (readLog e 5 (a.extra+16)) :=
    loadWord (s := s5) (d := 10) (b := 1) (off := 16) ha.1 code4 ha.2.running rfl
      pc5 (initAt _ ⟨5,by decide⟩) (by simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add]) (canCount he read4 true) (countAfter he x w4 true)
  have pc6 : s6.pc = pcAt e 6 := advancePcAt (s := put s5 10 (addr a.second)) pc5
  let s7 := (put s6 9 (addr (total a))).advancePC
  have t6 : Fragment e s6 s7 (quiet e 6) := by
    apply one (s := s6) ha.1 (initAt _ ⟨6,by decide⟩) code4 ha.2.running pc6 rfl rfl
    · change e.prog.evalInst (regOp .ADD (r 9) (r 11) (r 10)) s6 = _
      rw [addRegStep]
      unfold s7
      simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add]
      rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc6,rfl,rfl,rfl⟩
  have pc7 : s7.pc = pcAt e 7 := advancePcAt (s := put s6 9 (addr (total a))) pc6
  let s8 := (s7.setMem (s7.mem.write64 (addr (a.out+16)) (addr (total a)))).advancePC
  obtain ⟨t7,code8,w8⟩ := emit ha (b := s7) code4 ha.2.running rfl 7 (r 9) 2 16
    (a.out+16) (total a) pc7 (initAt _ ⟨7,by decide⟩)
    (by simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add]) (by change get s7 9 = _;simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add])
    (by omega) (by unfold Fits;omega) write4 (allowHeader a (by decide : 16+8 ≤ 24))
  obtain ⟨read8,write8⟩ := permission (addr (a.out+16)) (addr (total a)) read4 write4
  have pc8 : s8.pc = pcAt e 8 := advancePcAt (s := s7.setMem (s7.mem.write64 (addr (a.out+16)) (addr (total a)))) pc7
  let s9 := (put s8 12 (addr (a.out+24))).advancePC
  have t8 : Fragment e s8 s9 (quiet e 8) := by
    apply one (s := s8) ha.1 (initAt _ ⟨8,by decide⟩) code8 ha.2.running pc8 rfl rfl
    · change e.prog.evalInst (immOp .ADD 12 2 24) s8 = _
      rw [stepPtr,show (24 : BitVec 12).zeroExtend 64 = addr 24 from rfl]
      unfold s9
      simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc8,rfl,rfl,rfl⟩
  have pc9 : s9.pc = pcAt e 9 := advancePcAt (s := put s8 12 (addr (a.out+24))) pc8
  let s10 := (put s9 13 (addr (a.prior+24))).advancePC
  have t9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (s := s9) ha.1 (initAt _ ⟨9,by decide⟩) code8 ha.2.running pc9 rfl rfl
    · change e.prog.evalInst (immOp .ADD 13 0 24) s9 = _
      rw [stepPtr,show (24 : BitVec 12).zeroExtend 64 = addr 24 from rfl]
      unfold s10
      simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc9,rfl,rfl,rfl⟩
  have pc10 : s10.pc = pcAt e 10 := advancePcAt (s := put s9 13 (addr (a.prior+24))) pc9

  have h : Ready e m a false 0 0 10 a.first s10 := by
    refine ⟨code8,ha.2.running,pc10,start he x w4 w8,rfl,rfl,?_,?_,?_,?_,?_,read8,write8⟩
    · simp (config := {decide := true}) only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add] <;> rfl
    · simp (config := {decide := true}) only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add] <;> rfl
    · simp (config := {decide := true}) only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add] <;> rfl
    · simp (config := {decide := true}) only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,memGet,getPutOther,getPutSame,prior,extra,out,← BitVec.ofNat_add] <;> rfl

    · intro j l u
      simp only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,memGet,
        getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 10 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 13 < 18))]
      rfl
  obtain ⟨z,w,post⟩ := guard he ha false h (secondLog e a) (fun _ hb => second he ha hb)
  exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ (t4 _ _ (t5 _ _ (t6 _ _ (t7 _ _ (t8 _ _ (t9 _ _ (w)))))))))),post⟩

private def Allowed (a : Args) (x : DataAccess) : Prop :=
  x.bytes = 8 ∧ Access a x.write x.address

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
  h.add i [⟨false,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ⟨rfl,ok⟩)

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Access a true (addr p)) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i [⟨true,addr p,8⟩] (fun x hx => by rw [List.mem_singleton.mp hx];exact ⟨rfl,ok⟩)

private theorem loopSafe {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (side : Bool) {tail : List Event} {fuel : Nat} (t : Safe e a tail fuel)
    (n left : Nat) (le : n+48*left = span a side) :
    Safe e a (loopLog e a side tail n left) (fuel+16*left) := by
  induction left generalizing n with
  | zero => exact t
  | succ j ih =>
    rw [loopLog]
    have z := ih (n+48) (by omega)
    let k := entryPC side
    have h6 := (((z.skip (k+15)).skip (k+14)).skip (k+13)).skip (k+12)
    have h5 := (h6.store (k+11) _ (dstWrite he side (n+40) (by omega))).load
      (k+10) _ (srcRead he side (n+40) (by omega))
    have h4 := (h5.store (k+9) _ (dstWrite he side (n+32) (by omega))).load
      (k+8) _ (srcRead he side (n+32) (by omega))
    have h3 := (h4.store (k+7) _ (dstWrite he side (n+24) (by omega))).load
      (k+6) _ (srcRead he side (n+24) (by omega))
    have h2 := (h3.store (k+5) _ (dstWrite he side (n+16) (by omega))).load
      (k+4) _ (srcRead he side (n+16) (by omega))
    have h1 := (h2.store (k+3) _ (dstWrite he side (n+8) (by omega))).load
      (k+2) _ (srcRead he side (n+8) (by omega))
    have h0 := (h1.store (k+1) _ (dstWrite he side (n+0) (by omega))).load
      (k+0) _ (srcRead he side (n+0) (by omega))

    exact h0.extendFuel (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have endLog : Safe e a [quiet e 46,quiet e 47] 2 :=
    ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  have b := loopSafe he true endLog 0 a.second (by rw [Nat.zero_add];rfl)
  have c := ((b.skip 29).skip 28).load 27 (a.extra+16) (hdrRead he true)
  have d := loopSafe he false c 0 a.first (by rw [Nat.zero_add];rfl)
  have f := (((d.skip 10).skip 9).skip 8).store 7 _ (hdrWrite he 16 (by decide))
  have g := ((f.skip 6).load 5 (a.extra+16) (hdrRead he true)).load 4 (a.prior+16) (hdrRead he false)
  have h := ((g.store 3 _ (hdrWrite he 8 (by decide))).skip 2).store 1 _ (hdrWrite he 0 (by decide))
  exact (h.skip 0).extendFuel (by unfold stepBound total;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq

  obtain ⟨bytes,ok⟩ := hs.accesses _ hx
  exact ok j (by rw [← bytes];exact List.mem_range.mp hj)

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


  have same (side : Bool) (tail : List Event) (n j : Nat) :
      loopLog e₁ a side tail n j = loopLog e₂ a side tail n j := by
    induction j generalizing n with
    | zero => rfl
    | succ j ih =>
      rw [loopLog,loopLog,ih]
      simp only [rowLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,secondLog,same,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.ConcatWithdrawals.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2000038, 0x2100000, 0, 0, 24, 24⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := if _p = 0x2000038 ∨ _p = 0x2000040 then 24 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 192 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.prior)).write 1 (addr sampleArgs.extra)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 192
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 192 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 192),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 192 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals try apply ListEntry.mk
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100018 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000050) ∨ (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000050) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100018 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.ConcatWithdrawals
