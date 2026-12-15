import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.DbDropSidecars
import LanternModels.ARM64.lantern_db_drop_sidecarsImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.DbDropSidecars

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbDropSidecars
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 12+9*count a
abbrev words (_p : Preset) := lantern_db_drop_sidecars.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op



private abbrev selectMin : Instr := .condSelect .W64 .CSEL (r 9) (r 9) (r 10) .CC
private abbrev instruction (i : Nat) : Instr := (#[
  loadOff 9 1 0,loadOff 10 0 16,regOp .SUBS .xzr (r 9) (r 10),selectMin,loadOff 11 0 8,
  regOp .SUBS .xzr (r 9) (r 11),.bCond .LS 52,regOp .SUB (r 11) (r 9) (r 11),
  loadOff 12 0 24,regOp .ADD (r 12) (r 0) (r 12),
  publish .xzr 12 40,publish .xzr 12 48,publish .xzr 12 56,publish .xzr 12 64,
  publish .xzr 12 72,publish .xzr 12 80,immOp .ADD 12 12 104,immOp .SUB 11 11 1,
  .cbz .W64 true (r 11) (-32),movZ 0 0,retInst] : Array Instr)[i]!

private theorem op (p : Preset) (i : Fin 21) : Enc p i.val (instruction i.val) := by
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
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1) true).1).advancePC = _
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


private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n i pc left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e pc
  cleared : Clear m a s.mem.read8 n i
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  ptr : get s 12 = addr (row a n)
  counter : get s 11 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true

private theorem store {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s : State} {n i k left : Nat}
    (h : Ready e m a n i k left s) (hi : n < count a) (hd : i+8 ≤ 48)
    (enc : Enc a.preset k (publish .xzr 12 (addr (40+i)))) :
    ∃ b, Ready e m a n (i+8) (k+1) left b ∧ ∀ l, Runs e m a b l →
      Runs e m a s (writeLog e k (field a n+i) :: l) := by
  have ptr : get s 12 + addr (40+i) = addr (field a n+i) := by
    rw [h.ptr,← BitVec.ofNat_add,field,Nat.add_assoc]
  obtain ⟨t,code,w⟩ := emit ha (b := s) h.code h.running h.sp k .xzr 12 (40+i) (field a n+i) 0
    h.pcEq enc ptr rfl (by decide) (by have := bounds he;have := layout he hi;unfold Fits;omega)
    h.write (allow hi hd)
  let b := (s.setMem (s.mem.write64 (addr (field a n+i)) 0)).advancePC
  refine ⟨b,⟨code,h.running,advancePcAt (s := s.setMem _) h.pcEq,extend h.cleared hi hd w,h.sp,h.fp,
    h.ptr,h.counter,h.saved,?_⟩,fun _ rest => ?_⟩
  · intro q hq
    change (s.mem.write64 (addr (field a n+i)) 0).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using h.write q hq
  · obtain ⟨z,walk,post⟩ := rest
    exact ⟨z,t _ _ walk,post⟩

def rowLog (e : Env) (a : Args) (n : Nat) (l : List Event) :=
  writeLog e 10 (field a n+0) ::
  writeLog e 11 (field a n+8) ::
  writeLog e 12 (field a n+16) ::
  writeLog e 13 (field a n+24) ::
  writeLog e 14 (field a n+32) ::
  writeLog e 15 (field a n+40) ::
  quiet e 16 :: quiet e 17 :: quiet e 18 :: l

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _,0 => [quiet e 19,quiet e 20]
  | n,left+1 => rowLog e a n (loopLog e a (n+1) left)

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s0 : State} {n left : Nat}
    (h0 : Ready e m a n 0 10 (left+1) s0) (le : n+(left+1) = count a) :
    Runs e m a s0 (loopLog e a n (left+1)) := by
  suffices step : ∀ left n s0, Ready e m a n 0 10 (left+1) s0 → n+(left+1) = count a →
      (∀ j, left = j+1 → ∀ {b}, Ready e m a (n+1) 0 10 (j+1) b → Runs e m a b (loopLog e a (n+1) (j+1))) →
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
    obtain ⟨s1,h1,t0⟩ := store he ha h0 hi (by decide) (op _ ⟨10,by decide⟩)
    apply t0
    obtain ⟨s2,h2,t1⟩ := store he ha h1 hi (by decide) (op _ ⟨11,by decide⟩)
    apply t1
    obtain ⟨s3,h3,t2⟩ := store he ha h2 hi (by decide) (op _ ⟨12,by decide⟩)
    apply t2
    obtain ⟨s4,h4,t3⟩ := store he ha h3 hi (by decide) (op _ ⟨13,by decide⟩)
    apply t3
    obtain ⟨s5,h5,t4⟩ := store he ha h4 hi (by decide) (op _ ⟨14,by decide⟩)
    apply t4
    obtain ⟨s6,h6,t5⟩ := store he ha h5 hi (by decide) (op _ ⟨15,by decide⟩)
    apply t5

    let d := (put s6 12 (addr (row a (n+1)))).advancePC
    have inc : e.prog.evalInst (immOp .ADD 12 12 104) s6 = d := by
      rw [stepPtr,h6.ptr,show (104 : BitVec 12).zeroExtend 64 = addr 104 from rfl,← BitVec.ofNat_add]
      simp only [d,row,Nat.mul_succ,Nat.add_assoc]
    have ti : Fragment e s6 d (quiet e 16) :=
      one ha.1 (op _ ⟨16,by decide⟩) h6.code h6.running h6.pcEq rfl rfl inc
        (Event.mk.injEq .. |>.mpr ⟨h6.pcEq,h6.sp,rfl,rfl⟩)
    have pd : d.pc = pcAt e 17 := advancePcAt (s := put s6 12 _) h6.pcEq
    let f := (put d 11 (addr (left+1) - 1)).advancePC
    have dec := predStep e.prog d
    have eq : get d 11 = addr (left+1) := by
      simp (config := {decide := true}) only [d,getNext,getPutOther,h6.counter]
    rw [eq] at dec
    have tf : Fragment e d f (quiet e 17) :=
      one ha.1 (op _ ⟨17,by decide⟩) h6.code h6.running pd rfl rfl dec
        (Event.mk.injEq .. |>.mpr ⟨pd,h6.sp,rfl,rfl⟩)
    have pcf : f.pc = pcAt e 18 := advancePcAt (s := put d 11 _) pd
    have cnt : get f 11 = addr left := by
      simp only [f,getNext,getPutSame _ 11 _ (by decide),BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (addr left) 1
    let delta := (-32 : BitVec 64)
    let g := if addr left = 0 then f.advancePC else f.setPC (f.pc+delta)
    have br : e.prog.evalInst (.cbz .W64 true (r 11) delta) f = g := by
      change f.readReg64 (r 11) = _ at cnt
      simp [Program.evalInst,execInstWithSvc,State.readReg,cnt,g,beq_iff_eq,ne_eq,ite_not]
    have t3 : Fragment e f g (quiet e 18) :=
      one ha.1 (op _ ⟨18,by decide⟩) h6.code h6.running pcf rfl rfl br
        (Event.mk.injEq .. |>.mpr ⟨pcf,h6.sp,rfl,rfl⟩)

    suffices run : Runs e m a g (loopLog e a (n+1) left) by
      obtain ⟨z,w,post⟩ := run
      exact ⟨z,ti _ _ (tf _ _ (t3 _ _ w)),post⟩
    have saved (j : Nat) (l : 18 ≤ j) (u : j ≤ 30) : get f j = get e.state j := by
      simp only [f,d,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),h6.saved j l u]
    have ptr : get f 12 = addr (row a (n+1)) := by
      simp (config := {decide := true}) only [f,d,getNext,getPutSame,getPutOther]
    have clear := advance h6.cleared
    cases left with
    | zero =>
      have pos : f.advancePC.pc = pcAt e 19 := advancePcAt pcf
      rw [show n+1 = count a by omega] at clear
      exact finish ha (c := f.advancePC) h6.running pos h6.code h6.sp h6.fp saved 0
        (op _ ⟨19,by decide⟩) (op _ ⟨20,by decide⟩) (after he clear)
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
      refine ⟨h6.code,h6.running,pcForward pcf delta (by decide),clear,h6.sp,h6.fp,?_,?_,?_,h6.write⟩
      · rw [regPC];exact ptr
      · rw [regPC];exact cnt
      · intro k hk hu;rw [regPC];exact saved k hk hu
  exact rest
private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem selectStep (p : Program) (s : State) :
    p.evalInst selectMin s =
      (put s 9 (if ConditionHolds .CC s.pstate then get s 9 else get s 10)).advancePC := rfl

private theorem condLS (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds,subC,subZ,beq_iff_eq]
  bv_omega

def tailLog (e : Env) (a : Args) : List Event :=
  if limit a ≤ a.first then [quiet e 19,quiet e 20] else
  quiet e 7 :: readLog e 8 (a.db+24) :: quiet e 9 :: loopLog e a 0 (count a)

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.request :: readLog e 1 (a.db+16) :: quiet e 2 :: quiet e 3 ::
  readLog e 4 (a.db+8) :: quiet e 5 :: quiet e 6 :: tailLog e a

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have db : get s0 0 = addr a.db := ha.2.argRegs 0 (by simp [argsList])
  have req : get s0 1 = addr a.request := ha.2.argRegs 1 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have b := bounds he
  have read (i : Nat) (hi : i+8 ≤ 64) : s0.mem.canRead (addr (a.db+i)) 8 = true :=
    canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
      (.inl (cwWithin he.dbFit (by omega : i+8 ≤ a.extent) hj)))
  have cutoff : s0.mem.canRead (addr a.request) 8 = true :=
    canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
      (.inr (cwWithin he.requestFit (by decide : 0+8 ≤ 8) hj)))
  let s1 := (put s0 9 (addr a.cutoff)).advancePC
  have t0 : Fragment e s0 s1 (readLog e 0 a.request) :=
    loadWord (s := s0) (d := 9) (b := 1) (off := 0)
      ha.1 ha.2.loaded ha.2.running rfl pc0 (op _ ⟨0,by decide⟩)
      (by rw [req];exact BitVec.add_zero _) cutoff (by rw [← he.cutoffEq,← mem] <;> rfl)
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 9 (addr a.cutoff)) pc0
  let s2 := (put s1 10 (addr a.stop)).advancePC
  have t1 : Fragment e s1 s2 (readLog e 1 (a.db+16)) :=
    loadWord (s := s1) (d := 10) (b := 0) (off := 16)
      ha.1 ha.2.loaded ha.2.running rfl pc1 (op _ ⟨1,by decide⟩)
      (by simp (config := {decide := true}) only [s1,getNext,getPS,regPC,getPutOther,getPutSame,db,req,← BitVec.ofNat_add]) (read 16 (by decide)) (by rw [← he.endEq,← mem] <;> rfl)
  have pc2 : s2.pc = pcAt e 2 := advancePcAt (s := put s1 10 (addr a.stop)) pc1
  let s3 := (s2.setPState (AddWithCarry64 (addr a.cutoff) (~~~(addr a.stop)) true).2).advancePC
  have t2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (s := s2) ha.1 (op _ ⟨2,by decide⟩) ha.2.loaded ha.2.running pc2 rfl rfl
    · change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s2 = _
      rw [cmpStep];unfold s3;simp (config := {decide := true}) only [s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,db,req,← BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨pc2,rfl,rfl,rfl⟩
  have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := s2.setPState (AddWithCarry64 (addr a.cutoff) (~~~(addr a.stop)) true).2) pc2
  let s4 := (put s3 9 (addr (limit a))).advancePC
  have t3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (s := s3) ha.1 (op _ ⟨3,by decide⟩) ha.2.loaded ha.2.running pc3 rfl rfl
    · change e.prog.evalInst (selectMin) s3 = _
      rw [selectStep]
      have cond : ConditionHolds .CC s3.pstate = decide (a.cutoff < a.stop) := by
        change ConditionHolds .CC (AddWithCarry64 (addr a.cutoff) (~~~(addr a.stop)) true).2 = _
        rw [condCC];apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq,BitVec.lt_def,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.cutoff < 2^64),Nat.mod_eq_of_lt (by omega : a.stop < 2^64)]
      simp only [cond,decide_eq_true_eq]
      unfold s4
      simp (config := {decide := true}) only [s3,s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,db,req,← BitVec.ofNat_add]
      unfold limit
      split
      · rw [Nat.min_eq_left (by omega)]
      · rw [Nat.min_eq_right (by omega)]
    · exact Event.mk.injEq .. |>.mpr ⟨pc3,rfl,rfl,rfl⟩
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := put s3 9 (addr (limit a))) pc3
  let s5 := (put s4 11 (addr a.first)).advancePC
  have t4 : Fragment e s4 s5 (readLog e 4 (a.db+8)) :=
    loadWord (s := s4) (d := 11) (b := 0) (off := 8)
      ha.1 ha.2.loaded ha.2.running rfl pc4 (op _ ⟨4,by decide⟩)
      (by simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,db,req,← BitVec.ofNat_add]) (read 8 (by decide)) (by rw [← he.firstEq,← mem] <;> rfl)
  have pc5 : s5.pc = pcAt e 5 := advancePcAt (s := put s4 11 (addr a.first)) pc4
  let s6 := (s5.setPState (AddWithCarry64 (addr (limit a)) (~~~(addr a.first)) true).2).advancePC
  have t5 : Fragment e s5 s6 (quiet e 5) := by
    apply one (s := s5) ha.1 (op _ ⟨5,by decide⟩) ha.2.loaded ha.2.running pc5 rfl rfl
    · change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 11)) s5 = _
      rw [cmpStep];unfold s6;simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,db,req,← BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨pc5,rfl,rfl,rfl⟩
  have pc6 : s6.pc = pcAt e 6 := advancePcAt (s := s5.setPState (AddWithCarry64 (addr (limit a)) (~~~(addr a.first)) true).2) pc5

  let s7 := if limit a ≤ a.first then s6.setPC (s6.pc+52) else s6.advancePC
  have t6 : Fragment e s6 s7 (quiet e 6) := by
    apply one (s := s6) ha.1 (op _ ⟨6,by decide⟩) ha.2.loaded ha.2.running pc6 rfl rfl
    · change (if ConditionHolds .LS (AddWithCarry64 (addr (limit a)) (~~~(addr a.first)) true).2 then
        s6.setPC (s6.pc+52) else s6.advancePC) = _
      rw [condLS,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : limit a < 2^64),
        Nat.mod_eq_of_lt (by omega : a.first < 2^64)]
      simp only [decide_eq_true_eq,s7]
    · exact Event.mk.injEq .. |>.mpr ⟨pc6,rfl,rfl,rfl⟩
  suffices run : Runs e m a s7 (tailLog e a) by
    obtain ⟨z,w,post⟩ := run
    exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ (t4 _ _ (t5 _ _ (t6 _ _ w)))))),post⟩
  have saved (j : Nat) (l : 18 ≤ j) (u : j ≤ 30) : get s6 j = get e.state j := by
    simp only [s6,s5,s4,s3,s2,s1,getNext,getPS,
      getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18)),
      getPutOther _ _ _ _ (apartReg l u (by decide : 10 < 18)),
      getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18))];rfl
  unfold s7 tailLog
  split
  next stop =>
    have pos : (s6.setPC (s6.pc+52)).pc = pcAt e 19 := pcForward pc6 52 (by decide)
    have h := start m a
    have done : Clear m a m (count a) 0 := by rw [show count a = 0 by unfold count;omega];exact h
    have post : Post m a 0 s0.mem.read8 := by rw [mem];exact after he done
    exact finish ha (c := s6.setPC (s6.pc+52)) ha.2.running pos ha.2.loaded rfl rfl
      (fun j l u => by rw [regPC];exact saved j l u) 0 (op _ ⟨19,by decide⟩) (op _ ⟨20,by decide⟩) post
  rename_i nz
  let s7 := s6.advancePC
  have pc7 : s7.pc = pcAt e 7 := advancePcAt pc6
  let s8 := (put s7 11 (addr (count a))).advancePC
  have t7 : Fragment e s7 s8 (quiet e 7) := by
    apply one (s := s7) ha.1 (op _ ⟨7,by decide⟩) ha.2.loaded ha.2.running pc7 rfl rfl
    · change e.prog.evalInst (regOp .SUB (r 11) (r 9) (r 11)) s7 = _
      rw [subRegStep];unfold s8
      simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,db,req,← BitVec.ofNat_add]
      rw [show addr (limit a) - addr a.first = addr (count a) by
        have h : addr (limit a) = addr (count a) + addr a.first := by
          rw [← BitVec.ofNat_add,show count a + a.first = limit a by unfold count;omega]
        rw [h,BitVec.add_sub_cancel]]
    · exact Event.mk.injEq .. |>.mpr ⟨pc7,rfl,rfl,rfl⟩
  have pc8 : s8.pc = pcAt e 8 := advancePcAt (s := put s7 11 (addr (count a))) pc7
  let s9 := (put s8 12 (addr a.slots)).advancePC
  have t8 : Fragment e s8 s9 (readLog e 8 (a.db+24)) :=
    loadWord (s := s8) (d := 12) (b := 0) (off := 24)
      ha.1 ha.2.loaded ha.2.running rfl pc8 (op _ ⟨8,by decide⟩)
      (by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,db,req,← BitVec.ofNat_add]) (read 24 (by decide)) (by rw [← he.slotsEq,← mem] <;> rfl)
  have pc9 : s9.pc = pcAt e 9 := advancePcAt (s := put s8 12 (addr a.slots)) pc8
  let s10 := (put s9 12 (addr (row a 0))).advancePC
  have t9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (s := s9) ha.1 (op _ ⟨9,by decide⟩) ha.2.loaded ha.2.running pc9 rfl rfl
    · change e.prog.evalInst (regOp .ADD (r 12) (r 0) (r 12)) s9 = _
      rw [addRegStep];unfold s10
      simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPS,regPC,getPutOther,getPutSame,db,req,← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc9,rfl,rfl,rfl⟩
  have pc10 : s10.pc = pcAt e 10 := advancePcAt (s := put s9 12 (addr (row a 0))) pc9

  have ready : Ready e m a 0 0 10 (count a) s10 := by
    refine ⟨ha.2.loaded,ha.2.running,pc10,?_,rfl,rfl,?_,?_,?_,fun q h => (ha.2.writePerm q h).2⟩
    · change Clear m a s0.mem.read8 0 0;rw [mem];exact start m a
    · simp (config := {decide := true}) only [s10,getNext,getPutSame]
    · simp (config := {decide := true}) only [s10,s9,s8,getNext,getPutSame,getPutOther]
    · intro j l u
      simp only [s10,s9,s8,s7,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),saved j l u]
  obtain ⟨i,hi⟩ : ∃ i, count a = i+1 := ⟨count a-1,by unfold count;omega⟩
  rw [hi] at ready ⊢
  obtain ⟨z,w,post⟩ := loop he ha ready (by omega)
  exact ⟨z,t7 _ _ (t8 _ _ (t9 _ _ w)),post⟩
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


private theorem loopSafe (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (n left : Nat) (le : n+left = count a) :
    Safe e a (loopLog e a n left) (2+9*left) := by
  induction left generalizing n with
  | zero =>
    rw [loopLog]
    exact ⟨by simp [quiet],rfl,by simp [quiet],by simp <;> omega⟩
  | succ j ih =>
    rw [loopLog]
    have hi : n < count a := by omega
    have h6 := (((ih (n+1) (by omega)).skip 18).skip 17).skip 16
    have h5 := h6.store 15 _ (mark he hi 40 (by decide))
    have h4 := h5.store 14 _ (mark he hi 32 (by decide))
    have h3 := h4.store 13 _ (mark he hi 24 (by decide))
    have h2 := h3.store 12 _ (mark he hi 16 (by decide))
    have h1 := h2.store 11 _ (mark he hi 8 (by decide))
    have h0 := h1.store 10 _ (mark he hi 0 (by decide))

    exact h0.extendFuel (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have b := bounds he
  have read (i : Nat) (h : i+8 ≤ 64) : Access a false (addr (a.db+i)) :=
    fun _ hj => Or.inl (cwWithin he.dbFit (by omega : i+8 ≤ a.extent) hj)
  have first : Access a false (addr a.request) :=
    fun _ hj => Or.inr (cwWithin he.requestFit (by decide : 0+8 ≤ 8) hj)
  have tail : Safe e a (tailLog e a) (5+9*count a) := by
    unfold tailLog
    split
    · exact ⟨by simp [quiet],rfl,by simp [quiet],by simp <;> omega⟩
    · have loop := loopSafe e he 0 (count a) (Nat.zero_add _)
      exact (((loop.skip 9).load 8 _ (read 24 (by decide))).skip 7).extendFuel (by omega)
  have t := ((tail.skip 6).skip 5).load 4 _ (read 8 (by decide))
  have u := ((t.skip 3).skip 2).load 1 _ (read 16 (by decide))
  exact (u.load 0 _ first).extendFuel (by unfold stepBound;omega)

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


  have same (n j : Nat) : loopLog e₁ a n j = loopLog e₂ a n j := by
    induction j generalizing n with
    | zero => simp only [loopLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ j ih =>
      rw [loopLog,loopLog,ih]
      simp only [rowLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,tailLog,same,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.DbDropSidecars.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2100000, 64, 64, 0, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := if _p = 0x2000038 ∨ _p = 0x2000050 then 64 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 84 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.db)).write 1 (addr sampleArgs.request)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 84
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 84 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 84),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 84 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 84 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 84))]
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
    · intro q hq _
      obtain ⟨i,hi,_⟩ := hq
      exact (Nat.not_lt_zero _ hi).elim
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000078) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      obtain ⟨i,hi,_⟩ := hq
      exact (Nat.not_lt_zero _ hi).elim

end Lantern.ARM64.DbDropSidecars
