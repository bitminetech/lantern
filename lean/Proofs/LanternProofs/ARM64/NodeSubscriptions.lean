import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeSubscriptions
import LanternReference.NodeSubnetsWant
import LanternReference.NodeSyncnetsWant
import LanternReference.GetBalanceAfterWithdrawals
import LanternModels.ARM64.lantern_node_subnets_wantImage
import LanternModels.ARM64.lantern_node_syncnets_wantImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeSubscriptions

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeSubscriptions
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsl lslStep)
private abbrev contract := spec
abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 9+9*width a.version
def words : Variant → Array (BitVec 32)
  | .attestation => lantern_node_subnets_want.words0
  | .sync => lantern_node_syncnets_want.words0


private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev Enc (p : Variant) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op




private abbrev choose : Instr := .condSelect .W64 .CSEL (r 12) (r 13) .xzr .CC
private abbrev combine : Instr := .logicalShift .W64 .ORR (r 9) (r 9) (r 10) .LSL 0

private abbrev instruction (p : Variant) (i : Nat) : Instr := (#[
  loadOff 10 1 0,movZ 9 0,movZ 13 1,movZ 11 (BitVec.ofNat 16 (width p)),
  immOp .SUB 11 11 1,lsl 12 11 3,regOp .ADD (r 12) (r 0) (r 12),loadOff 12 12 0,
  regOp .SUBS .xzr (r 10) (r 12),choose,regOp .ADD (r 9) (r 9) (r 9),
  regOp .ADD (r 9) (r 9) (r 12),.cbz .W64 true (r 11) (-32),loadOff 10 2 0,
  combine,publish (r 9) 2 0,movZ 0 0,retInst] : Array Instr)[i]!

private theorem op (p : Variant) (i : Fin 18) : Enc p i.val (instruction p i.val) := by
  cases p <;> decide +revert

def program (e : Env) (p : Variant) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Variant) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * (words p).size
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.version ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Variant} (h : Image e p) {s : State}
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

private theorem codeAfterStore {e : Env} {p : Variant} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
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
    {p : Variant} (hi : Image e p) (enc : Enc p i op) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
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
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc];rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k : Nat) (src : Reg) (base off p n : Nat) (pc : b.pc = pcAt e k)
    (op : Enc a.version k (publish src base (addr off))) (ptr : get b base + addr off = addr p)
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
    (enc : Enc a.version k (movZ 0 status)) (lastOp : Enc a.version (k+1) retInst)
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
    (hi : Image e a.version) (loaded : e.prog.CodeLoaded s.mem) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (pc : s.pc = pcAt e i)
    (op : Enc a.version i (loadOff d b (addr off))) (loc : get s b + addr off = addr p)
    (read : s.mem.canRead (addr p) 8 = true) (val : u64At s.mem.read8 p = v) :
    Fragment e s (put s d (addr v)).advancePC (readLog e i p) := by
  have word : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetBalanceAfterWithdrawals.u64At_lt _ _)]
  apply one hi op loaded run pc rfl rfl
  · rw [loadField _ _ _ _ _ (loc.symm ▸ read),loc,word]
  · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

private theorem predStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1) true).1).advancePC = _
  rw [subResult]




private theorem regPC (s : State) (p : BitVec 64) (i : Nat) : get (s.setPC p) i = get s i := rfl

private theorem memGet (s : State) (v : Arm64.Memory) (k : Nat) : get (s.setMem v) k = get s k := rfl

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]


private theorem chooseStep (p : Program) (s : State) :
    p.evalInst choose s =
      (put s 12 (if ConditionHolds .CC s.pstate then get s 13 else 0)).advancePC := rfl

private theorem combineStep (p : Program) (s : State) :
    p.evalInst combine s = (put s 9 (get s 9 ||| get s 10)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,combine,State.writeReg,State.readReg,
    evalLogical,shiftVal,shift64,put,r,argReg];rfl

private theorem sh (n : Nat) : addr n <<< 3 = addr (8*n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm]
  change addr n * addr 8 = _
  rw [← BitVec.ofNat_mul]

def loopLog (e : Env) (a : Args) : Nat → List Event
  | 0 => [readLog e 13 a.mask,quiet e 14,writeLog e 15 a.mask,quiet e 16,quiet e 17]
  | n+1 => quiet e 4 :: quiet e 5 :: quiet e 6 :: readLog e 7 (atIndex a n) ::
    quiet e 8 :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: loopLog e a n

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.time :: quiet e 1 :: quiet e 2 :: quiet e 3 :: loopLog e a (width a.version)

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n j : Nat)
    (s : State) : Prop where
  pc : s.pc = pcAt e (if n = 0 then 13 else 4)
  run : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  mem : s.mem = e.state.mem
  base : get s 0 = addr a.expiry
  ptr : get s 2 = addr a.mask
  acc : get s 9 = flags m a n j
  time : get s 10 = word m a.time
  cnt : get s 11 = addr n
  unit : get s 13 = 1
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args}

private theorem close (he : Entry m a) (ha : admitted e m a) {s : State}
    (h : Ready e m a 0 (width a.version) s) : Runs e m a s (loopLog e a 0) := by
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have mem : s.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
  let s14 := (put s 10 (word m a.mask)).advancePC
  have t13 : Fragment e s s14 (readLog e 13 a.mask) := by
    unfold s14
    rw [word_eq]
    exact loadWord (s := s) (d := 10) (b := 2) (off := 0) ha.1 loaded h.run h.sp h.pc
      (op _ ⟨13,by decide⟩) (by rw [h.ptr];exact BitVec.add_zero _)
      (by rw [h.mem];exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
        (.inr (.inr (inside he.maskFit hj))))) (by rw [mem])
  have pc14 : s14.pc = pcAt e 14 := advancePcAt (s := put s 10 _) (show s.pc = pcAt e 13 from h.pc)
  let s15 := (put s14 9 (addr (ref m a))).advancePC
  have t14 : Fragment e s14 s15 (quiet e 14) := by
    apply one (s := s14) (op := combine) ha.1 (op _ ⟨14,by decide⟩) loaded h.run pc14 rfl rfl
    · rw [combineStep]
      simp (config := {decide := true}) only [s15,s14,getNext,getPutOther,getPutSame,h.acc,value]
    · exact Event.mk.injEq .. |>.mpr ⟨pc14,h.sp,rfl,rfl⟩
  have pc15 : s15.pc = pcAt e 15 := advancePcAt (s := put s14 9 _) pc14
  have ptr : get s15 2 + addr 0 = addr a.mask := by
    simp (config := {decide := true}) only [s15,s14,getNext,getPutOther,h.ptr,← BitVec.ofNat_add,Nat.add_zero]
  have val : s15.readReg64 (r 9) = addr (ref m a) := by
    change get s15 9 = _
    simp (config := {decide := true}) only [s15,getNext,getPutSame]
  have wr : ∀ q, Writable a q → s15.mem.canWrite q 1 = true := by
    change ∀ q, Writable a q → s.mem.canWrite q 1 = true
    rw [h.mem];exact fun q hq => (ha.2.writePerm q hq).2
  obtain ⟨t15,code,w⟩ := emit (b := s15) ha loaded h.run h.sp 15 (r 9) 2 0 a.mask (ref m a)
    pc15 (op _ ⟨15,by decide⟩) ptr val (small m a) he.maskFit wr (fun _ h => h)
  let s16 := (s15.setMem (s15.mem.write64 (addr a.mask) (addr (ref m a)))).advancePC
  have pc16 : s16.pc = pcAt e 16 := advancePcAt (s := s15.setMem _) pc15
  have keep (k : Nat) (l : 18 ≤ k) (u : k ≤ 30) : get s16 k = get e.state k := by
    simp only [s16,s15,s14,getNext,memGet,getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18)),
       getPutOther _ _ _ _ (apartReg l u (by decide : 10 < 18)),h.saved k l u]
  have post : Post m a 0 s16.mem.read8 := by
    have w' : Write m a.mask (ref m a) s16.mem.read8 := by
      change Write s.mem.read8 a.mask (ref m a) s16.mem.read8 at w
      rw [mem] at w
      exact w
    exact ⟨⟨rfl,w'.holds⟩,w'.frame⟩
  obtain ⟨z,f,ret⟩ := finish (c := s16) ha h.run pc16 code h.sp h.fp keep 0
    (op _ ⟨16,by decide⟩) (op _ ⟨17,by decide⟩) post
  exact ⟨z,t13 _ _ (t14 _ _ (t15 _ _ f)),ret⟩


private theorem iterate (he : Entry m a) (ha : admitted e m a) {s : State} {i j : Nat}
    (h : Ready e m a (i+1) j s) (bound : i+1+j = width a.version) :
    ∃ t, Ready e m a i (j+1) t ∧ ∀ l, Runs e m a t l →
      Runs e m a s (quiet e 4 :: quiet e 5 :: quiet e 6 :: readLog e 7 (atIndex a i) ::
        quiet e 8 :: quiet e 9 :: quiet e 10 :: quiet e 11 :: quiet e 12 :: l) := by
  have hi : i < width a.version := by omega
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have mem : s.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
  have pc4 : s.pc = pcAt e 4 := h.pc
  let s5 := (put s 11 (addr i)).advancePC
  have t4 : Fragment e s s5 (quiet e 4) := by
    apply one (s := s) (op := immOp .SUB 11 11 1) ha.1 (op _ ⟨4,by decide⟩) loaded h.run pc4 rfl rfl
    · rw [predStep,h.cnt,show addr (i+1) = addr i+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
    · exact Event.mk.injEq .. |>.mpr ⟨pc4,h.sp,rfl,rfl⟩
  have pc5 : s5.pc = pcAt e 5 := advancePcAt (s := put s 11 (addr i)) pc4
  let s6 := (put s5 12 (addr (8*i))).advancePC
  have t5 : Fragment e s5 s6 (quiet e 5) := by
    apply one (s := s5) (op := lsl 12 11 3) ha.1 (op _ ⟨5,by decide⟩) loaded h.run pc5 rfl rfl
    · rw [lslStep _ _ _ _ _ (by decide) (by decide)]
      change (put s5 12 (get s5 11 <<< 3)).advancePC = _
      rw [show get s5 11 = addr i by simp (config := {decide := true}) only [s5,getNext,getPS,getPutSame,getPutOther],sh]
    · exact Event.mk.injEq .. |>.mpr ⟨pc5,h.sp,rfl,rfl⟩
  have pc6 : s6.pc = pcAt e 6 := advancePcAt (s := put s5 12 (addr (8*i))) pc5
  let s7 := (put s6 12 (addr (atIndex a i))).advancePC
  have t6 : Fragment e s6 s7 (quiet e 6) := by
    apply one (s := s6) (op := regOp .ADD (r 12) (r 0) (r 12)) ha.1 (op _ ⟨6,by decide⟩) loaded h.run pc6 rfl rfl
    · rw [addRegStep];unfold s7
      simp (config := {decide := true}) only [s6,s5,getNext,getPS,getPutSame,getPutOther,h.base,← BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc6,h.sp,rfl,rfl⟩
  have pc7 : s7.pc = pcAt e 7 := advancePcAt (s := put s6 12 (addr (atIndex a i))) pc6

  let s8 := (put s7 12 (word m (atIndex a i))).advancePC
  have t7 : Fragment e s7 s8 (readLog e 7 (atIndex a i)) := by
    unfold s8
    rw [word_eq]
    exact loadWord (s := s7) (d := 12) (b := 12) (off := 0) ha.1 loaded h.run h.sp pc7
      (op _ ⟨7,by decide⟩) (by simp (config := {decide := true}) only [s7,s6,s5,getNext,getPS,getPutSame,getPutOther,← BitVec.ofNat_add,Nat.add_zero])
      (by change s.mem.canRead _ 8 = true;rw [h.mem]
          exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
            (allow hi (inside (fits he hi) hj)))) (by change u64At s.mem.read8 _ = _;rw [mem])
  have pc8 : s8.pc = pcAt e 8 := advancePcAt (s := put s7 12 _) pc7
  let s9 := (s8.setPState (AddWithCarry64 (word m a.time) (~~~(word m (atIndex a i))) true).2).advancePC
  have t8 : Fragment e s8 s9 (quiet e 8) := by
    apply one (s := s8) (op := regOp .SUBS .xzr (r 10) (r 12)) ha.1 (op _ ⟨8,by decide⟩) loaded h.run pc8 rfl rfl
    · rw [cmpStep];unfold s9
      simp (config := {decide := true}) only [s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther,h.time]
    · exact Event.mk.injEq .. |>.mpr ⟨pc8,h.sp,rfl,rfl⟩
  have pc9 : s9.pc = pcAt e 9 := advancePcAt (s := s8.setPState (AddWithCarry64 (word m a.time) (~~~(word m (atIndex a i))) true).2) pc8
  let s10 := (put s9 12 (if live m a i then 1#64 else 0#64)).advancePC
  have t9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (s := s9) (op := choose) ha.1 (op _ ⟨9,by decide⟩) loaded h.run pc9 rfl rfl
    · rw [chooseStep]
      have c : ConditionHolds .CC s9.pstate = live m a i := condCC _ _
      rw [c];unfold s10
      simp (config := {decide := true}) only [s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther,h.unit];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc9,h.sp,rfl,rfl⟩
  have pc10 : s10.pc = pcAt e 10 := advancePcAt (s := put s9 12 (if live m a i then 1#64 else 0#64)) pc9
  let s11 := (put s10 9 (flags m a (i+1) j + flags m a (i+1) j)).advancePC
  have t10 : Fragment e s10 s11 (quiet e 10) := by
    apply one (s := s10) (op := regOp .ADD (r 9) (r 9) (r 9)) ha.1 (op _ ⟨10,by decide⟩) loaded h.run pc10 rfl rfl
    · rw [addRegStep];unfold s11
      simp (config := {decide := true}) only [s10,s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther,h.acc]
    · exact Event.mk.injEq .. |>.mpr ⟨pc10,h.sp,rfl,rfl⟩
  have pc11 : s11.pc = pcAt e 11 := advancePcAt (s := put s10 9 (flags m a (i+1) j + flags m a (i+1) j)) pc10
  let s12 := (put s11 9 (flags m a i (j+1))).advancePC
  have t11 : Fragment e s11 s12 (quiet e 11) := by
    apply one (s := s11) (op := regOp .ADD (r 9) (r 9) (r 12)) ha.1 (op _ ⟨11,by decide⟩) loaded h.run pc11 rfl rfl
    · rw [addRegStep];unfold s12
      simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther]
      rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc11,h.sp,rfl,rfl⟩
  have pc12 : s12.pc = pcAt e 12 := advancePcAt (s := put s11 9 (flags m a i (j+1))) pc11

  let t := if i = 0 then s12.advancePC else s12.setPC (s12.pc+(-32))
  have cnt : get s12 11 = addr i := by simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther]
  have t12 : Fragment e s12 t (quiet e 12) := by
    apply one (s := s12) (op := .cbz .W64 true (r 11) (-32)) ha.1
      (op _ ⟨12,by decide⟩) loaded h.run pc12 rfl rfl
    · have eq : addr i = 0#64 ↔ i = 0 := by
        have := limits a.version
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)]
        rfl
      change s12.readReg64 (r 11) = _ at cnt
      simp [Program.evalInst,execInstWithSvc,State.readReg,cnt,t,beq_iff_eq,eq,ne_eq,ite_not]
    · exact Event.mk.injEq .. |>.mpr ⟨pc12,h.sp,rfl,rfl⟩
  have same (k : Nat) : get t k = get s12 k := by
    unfold t;split
    · exact getNext _ _
    · exact regPC _ _ _
  refine ⟨t,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · unfold t;split
    · exact advancePcAt pc12
    · exact pcForward pc12 (-32) (by decide)
  · unfold t;split <;> exact h.run
  · unfold t;split <;> exact h.sp
  · unfold t;split <;> exact h.fp
  · unfold t;split <;> exact h.mem
  · rw [same];simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther,h.base]
  · rw [same];simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther,h.ptr]
  · rw [same];simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther]
  · rw [same];simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther,h.time]
  · rw [same];exact cnt
  · rw [same];simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,getNext,getPS,getPutSame,getPutOther,h.unit]

  · intro k lo up;rw [same]
    simp only [s12,s11,s10,s9,s8,s7,s6,s5,getNext,getPS,
      getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 12 < 18)),h.saved k lo up]
  · rintro l ⟨z,f,ok⟩
    exact ⟨z,t4 _ _ (t5 _ _ (t6 _ _ (t7 _ _ (t8 _ _ (t9 _ _ (t10 _ _ (t11 _ _ (t12 _ _ f)))))))),ok⟩

private theorem loop (he : Entry m a) (ha : admitted e m a) {s : State} {i j : Nat}
    (h : Ready e m a i j s) (bound : i+j = width a.version) : Runs e m a s (loopLog e a i) := by
  induction i generalizing s j with
  | zero =>
    rw [Nat.zero_add] at bound
    subst j
    exact close he ha h
  | succ i ih =>
    obtain ⟨t,H,next⟩ := iterate he ha h bound
    exact next _ (ih H (by omega))


private theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have base : get s0 0 = addr a.expiry := ha.2.argRegs 0 (by simp [argsList])
  have time : get s0 1 = addr a.time := ha.2.argRegs 1 (by simp [argsList])
  have mask : get s0 2 = addr a.mask := ha.2.argRegs 2 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  let s1 := (put s0 10 (word m a.time)).advancePC
  have t0 : Fragment e s0 s1 (readLog e 0 a.time) := by
    unfold s1
    rw [word_eq]
    exact loadWord (s := s0) (d := 10) (b := 1) (off := 0) ha.1 ha.2.loaded ha.2.running rfl pc0
      (op _ ⟨0,by decide⟩) (by rw [time];exact BitVec.add_zero _)
      (canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (.inl (inside he.timeFit hj)))) (by rw [mem])
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 10 _) pc0
  let s2 := (put s1 9 (0)).advancePC
  have t1 : Fragment e s1 s2 (quiet e 1) := by
    apply one (s := s1) (op := movZ 9 0) ha.1 (op _ ⟨1,by decide⟩) ha.2.loaded ha.2.running pc1 rfl rfl
    · rw [movZStep];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc1,rfl,rfl,rfl⟩
  have pc2 : s2.pc = pcAt e 2 := advancePcAt (s := put s1 9 _) pc1
  let s3 := (put s2 13 (1)).advancePC
  have t2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (s := s2) (op := movZ 13 1) ha.1 (op _ ⟨2,by decide⟩) ha.2.loaded ha.2.running pc2 rfl rfl
    · rw [movZStep];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc2,rfl,rfl,rfl⟩
  have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := put s2 13 _) pc2
  let s4 := (put s3 11 (addr (width a.version))).advancePC
  have t3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (s := s3) (op := movZ 11 (BitVec.ofNat 16 (width a.version))) ha.1 (op _ ⟨3,by decide⟩) ha.2.loaded ha.2.running pc3 rfl rfl
    · rw [movZStep]
      have eq : (BitVec.ofNat 16 (width a.version)).zeroExtend 64 = addr (width a.version) := by
        cases a.version <;> decide
      rw [eq]
    · exact Event.mk.injEq .. |>.mpr ⟨pc3,rfl,rfl,rfl⟩
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := put s3 11 _) pc3

  have h : Ready e m a (width a.version) 0 s4 := by
    refine ⟨?_,ha.2.running,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ite_eq_right (Nat.ne_of_gt (limits a.version).1)];exact pc4
    all_goals simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutOther,getPutSame,base,mask,flags]
    intro k lo up
    simp only [getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),
      getPutOther _ _ _ _ (apartReg lo up (by decide : 13 < 18))];rfl
  obtain ⟨z,w,post⟩ := loop he ha h rfl
  exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ w))),post⟩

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




private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have last : Safe e a [quiet e 16,quiet e 17] 2 :=
    ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  have finish := ((last.store 15 a.mask (fun _ h => inside he.maskFit h)).skip 14).load 13 a.mask
      (fun _ h => .inr (.inr (inside he.maskFit h)))
  have next (i : Nat) (hi : i ≤ width a.version) : Safe e a (loopLog e a i) (5+9*i) := by
    induction i with
    | zero => exact finish
    | succ i ih =>
      have ok : i < width a.version := by omega
      have p := (((((ih (by omega)).skip 12).skip 11).skip 10).skip 9).skip 8
      have x := p.load 7 (atIndex a i) (fun _ h => allow ok (inside (fits he ok) h))
      exact (((x.skip 6).skip 5).skip 4).extendFuel (by omega)
  have z := (((next _ (Nat.le_refl _)).skip 3).skip 2).skip 1
  exact (z.load 0 a.time (fun _ h => .inl (inside he.timeFit h))).extendFuel (by unfold stepBound;omega)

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
    | zero => simp only [loopLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ j ih =>
      rw [loopLog,loopLog,ih]
      simp only [readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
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

abbrev ControlTrace := Lantern.Reference.NodeSubscriptions.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)


private def sampleArgs0 : Args := ⟨.attestation, 0x2000038, 0x2100000, 0x2200000⟩
private def sampleBase0 : Lantern.Reference.Address := 0x37b040
private def sampleProg0 : Program := .ofWords sampleBase0 (words .attestation).toList
private def sampleData0 (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem0 : Arm64.Memory := {
  cells := fun p => if sampleBase0.toNat ≤ p.toNat ∧ p.toNat < sampleBase0.toNat + 72 then
    some (some Perm.rx, (sampleProg0).code[(p - sampleBase0).toNat]!)
    else some (some Perm.rw, sampleData0 p)
}
private def sampleEnv0 : Env := {
  state := {
    pc := sampleBase0
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs0.expiry)).write 1 (addr sampleArgs0.time)).write 2 (addr sampleArgs0.mask)
    mem := (sampleMem0)
    status := .Running
  }
  prog := (sampleProg0)
  base := sampleBase0
  textBytes := 72
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded0 : (sampleProg0).CodeLoaded (sampleMem0) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 72 at hi
  have hp : (sampleBase0 + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase0.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase0 + addr i - sampleBase0).toNat = i := by
    rw [show sampleBase0 + addr i - sampleBase0 = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem0).cells (sampleBase0 + addr i) = some (some Perm.rx, (sampleProg0).code[i]) := by
    simp only [sampleMem0, hp, show sampleBase0.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 72),
      getElem!_pos (sampleProg0).code i hi]
  change (sampleMem0).read8 (sampleBase0 + addr i) = _ ∧ (sampleMem0).perm (sampleBase0 + addr i) = some Perm.rx ∧
    (sampleMem0).isLazyFree (sampleBase0 + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc];exact ⟨rfl, rfl⟩

private theorem samplePerm0 (q : Lantern.Reference.Address) (hq : 0x37b040 + 72 ≤ q.toNat) :
    (sampleMem0).canRead q 1 = true ∧ (sampleMem0).canWrite q 1 = true := by
  have hc : (sampleMem0).cells q = some (some Perm.rw, sampleData0 q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity0 : ∃ e m a, Lantern.Reference.NodeSubnetsWant.spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv0), (sampleMem0).read8, sampleArgs0, ?_, ?_⟩
  · refine ⟨?_,rfl⟩
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := (sampleLoaded0)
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
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) ∨
        (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000238) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      exact (samplePerm0 q (by omega)).1
    · intro q hq
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      exact samplePerm0 q (by omega)

private def sampleArgs1 : Args := ⟨.sync, 0x2000038, 0x2100000, 0x2200000⟩
private def sampleBase1 : Lantern.Reference.Address := 0x37b040
private def sampleProg1 : Program := .ofWords sampleBase1 (words .sync).toList
private def sampleData1 (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem1 : Arm64.Memory := {
  cells := fun p => if sampleBase1.toNat ≤ p.toNat ∧ p.toNat < sampleBase1.toNat + 72 then
    some (some Perm.rx, (sampleProg1).code[(p - sampleBase1).toNat]!)
    else some (some Perm.rw, sampleData1 p)
}
private def sampleEnv1 : Env := {
  state := {
    pc := sampleBase1
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs1.expiry)).write 1 (addr sampleArgs1.time)).write 2 (addr sampleArgs1.mask)
    mem := (sampleMem1)
    status := .Running
  }
  prog := (sampleProg1)
  base := sampleBase1
  textBytes := 72
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded1 : (sampleProg1).CodeLoaded (sampleMem1) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 72 at hi
  have hp : (sampleBase1 + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase1.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase1 + addr i - sampleBase1).toNat = i := by
    rw [show sampleBase1 + addr i - sampleBase1 = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem1).cells (sampleBase1 + addr i) = some (some Perm.rx, (sampleProg1).code[i]) := by
    simp only [sampleMem1, hp, show sampleBase1.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 72),
      getElem!_pos (sampleProg1).code i hi]
  change (sampleMem1).read8 (sampleBase1 + addr i) = _ ∧ (sampleMem1).perm (sampleBase1 + addr i) = some Perm.rx ∧
    (sampleMem1).isLazyFree (sampleBase1 + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc];exact ⟨rfl, rfl⟩

private theorem samplePerm1 (q : Lantern.Reference.Address) (hq : 0x37b040 + 72 ≤ q.toNat) :
    (sampleMem1).canRead q 1 = true ∧ (sampleMem1).canWrite q 1 = true := by
  have hc : (sampleMem1).cells q = some (some Perm.rw, sampleData1 q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity1 : ∃ e m a, Lantern.Reference.NodeSyncnetsWant.spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv1), (sampleMem1).read8, sampleArgs1, ?_, ?_⟩
  · refine ⟨?_,rfl⟩
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := (sampleLoaded1)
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
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      change (0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 72) at himg
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) ∨
        (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000058) ∨
        (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      exact (samplePerm1 q (by omega)).1
    · intro q hq
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200008) at hq
      exact samplePerm1 q (by omega)

end Lantern.ARM64.NodeSubscriptions
