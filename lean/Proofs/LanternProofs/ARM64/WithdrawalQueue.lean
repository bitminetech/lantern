import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.WithdrawalQueue
import LanternModels.ARM64.lantern_update_pending_partial_withdrawalsImage
import LanternModels.ARM64.lantern_update_builder_pending_withdrawalsImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.WithdrawalQueue

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.WithdrawalQueue
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_m : Lantern.Reference.Memory) (a : Args) := 16 + 14 * remaining a
def words (p : Variant) := match p with
  | .mainPartial => lantern_update_pending_partial_withdrawals.words0
  | .mainPartialG => lantern_update_pending_partial_withdrawals.words1
  | .smallPartial => lantern_update_pending_partial_withdrawals.words2
  | .smallPartialG => lantern_update_pending_partial_withdrawals.words3
  | .mainBuilder => lantern_update_builder_pending_withdrawals.words0
  | .smallBuilder => lantern_update_builder_pending_withdrawals.words1

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (p : Variant) : BitVec 12 := BitVec.ofNat 12 (offset p / 4096)
private abbrev addBase (p : Variant) : Instr := .addSubImm .W64 .ADD (r 10) (r 0) (high p) true

private abbrev Enc (p : Variant) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op

private abbrev bodyEnd (p : Variant) := if builder p then 22 else 18
private abbrev low (p : Variant) := offset p % 4096
private abbrev scale : Instr := .dataProc3 .W64 .MADD (r 13) (r 9) (r 13) (r 12)
private abbrev headOp (p : Variant) (i : Nat) : Instr := (#[
  loadOff 9 1 0, .cbz .W64 false (r 9) (addr ((bodyEnd p+6)*4)),addBase p,
  loadOff 11 10 (addr (low p+8)),regOp .SUBS .xzr (r 9) (r 11),.bCond .CS (addr ((bodyEnd p+1)*4)),
  regOp .SUB (r 11) (r 11) (r 9),publish (r 11) 10 (addr (low p+8)),
  loadOff 12 10 (addr (low p)),regOp .ADD (r 12) (r 0) (r 12),
  movZ 13 (BitVec.ofNat 16 (stride p)),scale] : Array Instr)[i]!

private abbrev endOp (p : Variant) (i : Nat) : Instr := (#[
  immOp .ADD 13 13 (BitVec.ofNat 12 (stride p)),immOp .ADD 12 12 (BitVec.ofNat 12 (stride p)),
  immOp .SUB 11 11 1,.cbz .W64 true (r 11) (-(addr ((bodyEnd p-9)*4))),
  movZ 0 0,retInst,publish .xzr 10 (addr (low p+8)),movZ 0 0,retInst] : Array Instr)[i]!

private theorem initAt (p : Variant) (i : Fin 12) : Enc p i.val (headOp p i.val) := by
  cases p <;> decide +revert

private theorem tailAt (p : Variant) (i : Fin 9) : Enc p (bodyEnd p+i.val) (endOp p i.val) := by
  cases p <;> decide +revert

private theorem pairAt (p : Variant) (i : Fin (stride p / 8)) :
    Enc p (12+2*i.val) (loadOff 14 13 (addr (8*i.val))) ∧
    Enc p (12+2*i.val+1) (publish (r 14) 12 (addr (8*i.val))) := by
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


private theorem pageStep (p : Program) (s : State) (pr : Variant) :
    p.evalInst (addBase pr) s =
      (put s 10 (get s 0 + addr (offset pr / 4096 * 4096))).advancePC := by
  cases pr <;> simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res] <;> rfl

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
private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n i pc left : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e pc
  copied : Copied m a s.mem.read8 (n+i)
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  base : get s 13 = addr (src a+n)
  out : get s 12 = addr (dst a+n)
  counter : get s 11 = addr left
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Within a.state a.stateBytes q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private theorem pair {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ok : a.processed < a.count) (ha : admitted e m a) {s : State} {n i pc left : Nat} (h : Ready e m a n i pc left s)
    (le : n+i+8 ≤ span a)
    (op : Enc a.version pc (loadOff 14 13 (addr i)))
    (op' : Enc a.version (pc+1) (publish (r 14) 12 (addr i))) :
    ∃ b, Ready e m a n (i+8) (pc+2) left b ∧ ∀ l, Runs e m a b l →
      Runs e m a s (readLog e pc (src a+(n+i)) :: writeLog e (pc+1) (dst a+(n+i)) :: l) := by
  have loc : get s 13 + addr (i) = addr (src a+(n+i)) := by
    rw [h.base,← BitVec.ofNat_add,Nat.add_assoc]
  have access : s.mem.canRead (get s 13 + addr (i)) 8 = true := by
    rw [loc]
    obtain ⟨l,u,_⟩ := srcLayout he ok
    have hf : Fits (src a) (span a) := by have := sizes he;unfold Fits;omega
    apply canRead8_of_canRead1
    intro j hj
    apply h.read
    have hh := addr_within_sub hf le hj
    unfold Within at hh ⊢
    omega
  have word : s.mem.read64 (addr (src a+(n+i))) = addr (u64At m (src a+(n+i))) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),equalWord ok h.copied le,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetCurrentEpoch.u64At_lt _ _)]
  let val := addr (u64At m (src a+(n+i)))
  let t := (put s 14 val).advancePC
  have load : Fragment e s t (readLog e pc (src a+(n+i))) := by
    apply one ha.1 op h.code h.running h.pcEq
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ access,loc,word]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pcEq,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  have ptr : get t 12 + addr i = addr (dst a+(n+i)) := by
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.out,← BitVec.ofNat_add,Nat.add_assoc]
  have vt : get t 14 = val := by simp (config := {decide := true}) only [t,getNext,getPutSame]
  have pc1 : t.pc = pcAt e (pc+1) := advancePcAt (s := put s 14 _) h.pcEq
  obtain ⟨store,code,w⟩ := emit ha (b := t) h.code h.running h.sp (pc+1) (r 14) 12 i
    (dst a+(n+i)) (u64At m (src a+(n+i))) pc1 op' ptr vt (GetCurrentEpoch.u64At_lt _ _)
    (by have := sizes he;have := spanBound a;unfold Fits;omega) h.write (allow le)
  let b := (t.setMem (t.mem.write64 (addr (dst a+(n+i))) val)).advancePC
  have base : get t 13 = get s 13 := by simp (config := {decide := true}) only [t,getNext,getPutOther]
  have out : get t 12 = get s 12 := by simp (config := {decide := true}) only [t,getNext,getPutOther]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get t k = get e.state k := by
    simp only [t,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 14 < 18))]
    exact h.saved k lo up
  refine ⟨b,⟨code,h.running,advancePcAt (s := t.setMem _) pc1,extend he h.copied le w,h.sp,h.fp,
    base.trans h.base,out.trans h.out,?_,saved,?_,?_⟩,fun _ tail => ?_⟩
  · change get t 11 = _
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.counter]
  · intro q hq
    change (s.mem.write64 (addr (dst a+(n+i))) val).canRead q 1 = true
    have hp := h.read q hq
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] at hp ⊢
    exact ⟨hp.1,isLazyFree_write64_false _ _ _ _ hp.2⟩
  · intro q hq
    change (s.mem.write64 (addr (dst a+(n+i))) val).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using h.write q hq
  · obtain ⟨f,walk,post⟩ := tail
    exact ⟨f,load _ _ (store _ _ walk),post⟩





def rowLog (e : Env) (a : Args) (n : Nat) (l : List Event) : List Event :=
  readLog e 12 (src a+(n+0)) :: writeLog e 13 (dst a+(n+0)) ::
    readLog e 14 (src a+(n+8)) :: writeLog e 15 (dst a+(n+8)) ::
    readLog e 16 (src a+(n+16)) :: writeLog e 17 (dst a+(n+16)) ::
    (if builder a.version then readLog e 18 (src a+(n+24)) :: writeLog e 19 (dst a+(n+24)) ::
    readLog e 20 (src a+(n+32)) :: writeLog e 21 (dst a+(n+32)) ::
    l else l)

def loopLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => [quiet e (bodyEnd a.version+4),quiet e (bodyEnd a.version+5)]
  | n, left+1 => rowLog e a n (quiet e (bodyEnd a.version) :: quiet e (bodyEnd a.version+1) ::
      quiet e (bodyEnd a.version+2) :: quiet e (bodyEnd a.version+3) :: loopLog e a (n+width a) left)

private theorem row {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ok : a.processed < a.count) (ha : admitted e m a) {s0 : State} {n left : Nat}
    (h0 : Ready e m a n 0 12 left s0) (le : n+width a ≤ span a) :
    ∃ b, Ready e m a n (width a) (bodyEnd a.version) left b ∧ ∀ l, Runs e m a b l →
      Runs e m a s0 (rowLog e a n l) := by
  have lo : 24 ≤ width a := by unfold width stride;split <;> decide
  have op0 := pairAt a.version ⟨0,by unfold stride;split <;> decide⟩
  obtain ⟨s1,h1,t0⟩ := pair he ok ha h0 (by omega) op0.1 op0.2
  have op1 := pairAt a.version ⟨1,by unfold stride;split <;> decide⟩
  obtain ⟨s2,h2,t1⟩ := pair he ok ha h1 (by omega) op1.1 op1.2
  have op2 := pairAt a.version ⟨2,by unfold stride;split <;> decide⟩
  obtain ⟨s3,h3,t2⟩ := pair he ok ha h2 (by omega) op2.1 op2.2

  by_cases hb : builder a.version = true
  · have hw : width a = 40 := by simp [width,stride,hb]
    have op3 := pairAt a.version ⟨3,by unfold stride;simp [hb]⟩
    obtain ⟨s4,h4,t3⟩ := pair he ok ha h3 (by omega) op3.1 op3.2
    have op4 := pairAt a.version ⟨4,by unfold stride;simp [hb]⟩
    obtain ⟨s5,h5,t4⟩ := pair he ok ha h4 (by omega) op4.1 op4.2

    simp only [hw,bodyEnd,hb,ite_true,rowLog]
    exact ⟨s5,h5,fun _ run => t0 _ (t1 _ (t2 _ (t3 _ (t4 _ run))))⟩
  · simp only [width,stride,bodyEnd,hb,ite_false,rowLog]
    exact ⟨s3,h3,fun _ run => t0 _ (t1 _ (t2 _ run))⟩

private theorem stepPtr (p : Program) (s : State) (pr : Variant) (d : Nat) :
    p.evalInst (immOp .ADD d d (BitVec.ofNat 12 (stride pr))) s =
      (put s d (get s d + addr (stride pr))).advancePC := by
  cases pr <;> simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res] <;> rfl

private theorem predStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1) true).1).advancePC = _
  rw [subResult]


private theorem bump {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ok : a.processed < a.count) (ha : admitted e m a) {s : State} {n left : Nat}
    (h : Ready e m a n 0 12 (left+1) s) (le : n+Lantern.Reference.WithdrawalQueue.bytes a (left+1) = span a)
    (fit : left+1 ≤ remaining a)
    (ih : ∀ j, left = j+1 → ∀ {b : State}, Ready e m a (n+width a) 0 12 (j+1) b →
      Runs e m a b (loopLog e a (n+width a) (j+1))) : Runs e m a s (loopLog e a n (left+1)) := by
    have next : n + width a + Lantern.Reference.WithdrawalQueue.bytes a left = span a := by
      unfold Lantern.Reference.WithdrawalQueue.bytes at *
      rw [Nat.mul_succ] at le
      omega
    obtain ⟨b,hb,t⟩ := row he ok ha h (by omega)
    rw [loopLog]
    apply t
    let k := bodyEnd a.version
    let c := (put b 13 (addr (src a+n) + addr (width a))).advancePC
    have step0 := stepPtr e.prog b a.version 13
    rw [hb.base] at step0
    have pcc : c.pc = pcAt e (k+1) := advancePcAt (s := put b 13 (addr (src a+n) + addr (width a))) hb.pcEq
    have t0 : Fragment e b c (quiet e k) :=
      one ha.1 (tailAt _ ⟨0,by decide⟩) hb.code hb.running hb.pcEq rfl rfl step0
        (Event.mk.injEq .. |>.mpr ⟨hb.pcEq,hb.sp,rfl,rfl⟩)
    let d := (put c 12 (addr (dst a+n) + addr (width a))).advancePC
    have step1 := stepPtr e.prog c a.version 12
    have eq1 : get c 12 = _ := (show get c 12 = get b 12 by
      simp (config := {decide := true}) only [c,getNext,getPutOther]).trans hb.out
    rw [eq1] at step1
    have pcd : d.pc = pcAt e (k+2) := advancePcAt (s := put c 12 (addr (dst a+n) + addr (width a))) pcc
    have t1 : Fragment e c d (quiet e (k+1)) :=
      one ha.1 (tailAt _ ⟨1,by decide⟩) hb.code hb.running pcc rfl rfl step1
        (Event.mk.injEq .. |>.mpr ⟨pcc,hb.sp,rfl,rfl⟩)
    let f := (put d 11 (addr (left+1) - 1)).advancePC
    have step2 := predStep e.prog d
    have eq2 : get d 11 = _ := (show get d 11 = get b 11 by
      simp (config := {decide := true}) only [c,d,getNext,getPutOther]).trans hb.counter
    rw [eq2] at step2
    have pcf : f.pc = pcAt e (k+3) := advancePcAt (s := put d 11 (addr (left+1) - 1)) pcd
    have t2 : Fragment e d f (quiet e (k+2)) :=
      one ha.1 (tailAt _ ⟨2,by decide⟩) hb.code hb.running pcd rfl rfl step2
        (Event.mk.injEq .. |>.mpr ⟨pcd,hb.sp,rfl,rfl⟩)

    have cnt : get f 11 = addr left := by
      simp only [f,getNext,getPutSame _ 11 _ (by decide),BitVec.ofNat_add]
      exact BitVec.add_sub_cancel (addr left) 1
    let delta := -(addr ((k-9)*4))
    let g := if addr left = 0 then f.advancePC else f.setPC (f.pc+delta)
    have br : e.prog.evalInst (.cbz .W64 true (r 11) delta) f = g := by
      change f.readReg64 (r 11) = _ at cnt
      simp [Program.evalInst,execInstWithSvc,State.readReg,cnt,g,beq_iff_eq,ne_eq,ite_not]
    have t3 : Fragment e f g (quiet e (k+3)) :=
      one ha.1 (tailAt _ ⟨3,by decide⟩) hb.code hb.running pcf rfl rfl br
        (Event.mk.injEq .. |>.mpr ⟨pcf,hb.sp,rfl,rfl⟩)
    suffices run : Runs e m a g (loopLog e a (n+width a) left) by
      obtain ⟨z,w,post⟩ := run
      exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ w))),post⟩
    have saved (j : Nat) (l : 18 ≤ j) (u : j ≤ 30) : get f j = get e.state j := by
      simp only [f,d,c,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 13 < 18)),hb.saved j l u]
    cases left with
    | zero =>
      have last : n+width a = span a := by simpa [Lantern.Reference.WithdrawalQueue.bytes] using next
      have cp := hb.copied
      rw [last] at cp
      exact finish (c := f.advancePC) ha hb.running (advancePcAt pcf) hb.code hb.sp hb.fp saved
        0 (tailAt _ ⟨4,by decide⟩) (tailAt _ ⟨5,by decide⟩) (after he cp)
    | succ j =>
      have nz : addr (j+1) ≠ 0 := by
        have := countFit he
        unfold remaining at fit
        intro eq
        have hj := congrArg BitVec.toNat eq
        change (j+1) % 2^64 = 0 at hj
        omega
      simp only [g,ite_eq_right nz]
      apply ih j rfl
      refine ⟨hb.code,hb.running,pcForward pcf delta (by
        unfold delta k;generalize a.version = v;cases v <;> decide),hb.copied,hb.sp,hb.fp,?_,?_,cnt,saved,hb.read,hb.write⟩
      all_goals simp (config := {decide := true}) only [getPc,f,d,c,getNext,getPutSame,getPutOther,
        ← BitVec.ofNat_add,Nat.add_assoc]


private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ok : a.processed < a.count) (ha : admitted e m a) {s : State} {n left : Nat}
    (h : Ready e m a n 0 12 (left+1) s) (le : n+width a * (left+1) = span a)
    (fit : left+1 ≤ remaining a) : Runs e m a s (loopLog e a n (left+1)) := by
  induction left generalizing s n with
  | zero => exact bump he ok ha h le fit (by intros;omega)
  | succ j ih =>
    apply bump he ok ha h le fit
    intro i hi b hb
    cases hi
    rw [Nat.mul_succ] at le
    exact ih hb (by omega) (by omega)


private theorem loadWord {e : Env} {a : Args} {s : State} {d b i off p v : Nat}
    (hi : Image e a.version) (loaded : e.prog.CodeLoaded s.mem) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (pc : s.pc = pcAt e i)
    (op : Enc a.version i (loadOff d b (addr off))) (loc : get s b + addr off = addr p)
    (read : s.mem.canRead (addr p) 8 = true) (val : u64At s.mem.read8 p = v) :
    Fragment e s (put s d (addr v)).advancePC (readLog e i p) := by
  have word : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetCurrentEpoch.u64At_lt _ _)]
  apply one hi op loaded run pc rfl rfl
  · rw [loadField _ _ _ _ _ (loc.symm ▸ read),loc,word]
  · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

def moveLog (e : Env) (a : Args) : List Event :=
  readLog e 8 (header a) :: quiet e 9 :: quiet e 10 :: quiet e 11 :: loopLog e a 0 (remaining a)

private theorem move {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ok : a.processed < a.count) (ha : admitted e m a) {s : State}
    (code : e.prog.CodeLoaded s.mem) (run : s.status = .Running) (pc : s.pc = pcAt e 8)
    (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k)
    (base : get s 0 = addr a.state) (p : get s 9 = addr a.processed)
    (loc : get s 10 + addr (low a.version) = addr (header a))
    (cnt : get s 11 = addr (remaining a)) (w : Write m (lengthAt a) (remaining a) s.mem.read8)
    (read : ∀ q, Within a.state a.stateBytes q → s.mem.canRead q 1 = true)
    (write : ∀ q, Writable a q → s.mem.canWrite q 1 = true) : Runs e m a s (moveLog e a) := by
  have can : s.mem.canRead (addr (header a)) 8 = true := by
    exact canRead8_of_canRead1 _ _ (fun _ hj => read _
      (addr_within_sub he.stateFit (show offset a.version+8 ≤ a.stateBytes by
        have := headerWithin he;omega) hj))
  let b := (put s 12 (addr a.relative)).advancePC
  have t8 : Fragment e s b (readLog e 8 (header a)) :=
    loadWord (d := 12) ha.1 code run sp pc (initAt _ ⟨8,by decide⟩) loc can (preservedHeader he w)
  have pb : b.pc = pcAt e 9 := advancePcAt (s := put s 12 _) pc
  let c := (put b 12 (addr (dst a))).advancePC
  have t9 : Fragment e b c (quiet e 9) := by
    apply one (s := b) ha.1 (initAt _ ⟨9,by decide⟩) code run pb rfl rfl
    · change e.prog.evalInst (regOp .ADD (r 12) (r 0) (r 12)) b = _
      rw [addRegStep]
      simp (config := {decide := true}) only [c,b,getNext,getPutSame,getPutOther,base,← BitVec.ofNat_add,dst]
    · exact Event.mk.injEq .. |>.mpr ⟨pb,sp,rfl,rfl⟩
  have pc' : c.pc = pcAt e 10 := advancePcAt (s := put b 12 _) pb
  let d := (put c 13 (addr (width a))).advancePC
  have t10 : Fragment e c d (quiet e 10) := by
    apply one (s := c) ha.1 (initAt _ ⟨10,by decide⟩) code run pc' rfl rfl
    · change e.prog.evalInst (movZ 13 (BitVec.ofNat 16 (stride a.version))) c = _
      rw [movZStep,show (BitVec.ofNat 16 (stride a.version)).zeroExtend 64 = addr (width a) by
        unfold width stride;split <;> decide]
    · exact Event.mk.injEq .. |>.mpr ⟨pc',sp,rfl,rfl⟩
  have pd : d.pc = pcAt e 11 := advancePcAt (s := put c 13 _) pc'
  let f := (put d 13 (addr (src a))).advancePC
  have t11 : Fragment e d f (quiet e 11) := by
    apply one (s := d) ha.1 (initAt _ ⟨11,by decide⟩) code run pd rfl rfl
    · change (put d 13 (get d 12 + get d 9 * get d 13)).advancePC = _
      simp (config := {decide := true}) only [d,c,b,f,getNext,getPutSame,getPutOther,p,
        ← BitVec.ofNat_mul,← BitVec.ofNat_add,src,skip,Lantern.Reference.WithdrawalQueue.bytes,
        Nat.mul_comm a.processed]
    · exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  have ready : Ready e m a 0 0 12 (remaining a) f := by
    refine ⟨code,run,advancePcAt (s := put d 13 _) pd,start he w,sp,fp,?_,?_,?_,?_,read,write⟩
    · simp (config := {decide := true}) only [f,getNext,getPutSame,Nat.add_zero]
    · simp (config := {decide := true}) only [f,d,c,getNext,getPutSame,getPutOther,Nat.add_zero]
    · simp (config := {decide := true}) only [f,d,c,b,getNext,getPutSame,getPutOther,cnt]
    · intro j l u
      simp only [f,d,c,b,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 12 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 13 < 18)),saved j l u]
  have go : Runs e m a f (loopLog e a 0 (remaining a)) := by
    cases h : remaining a with
    | zero => unfold remaining at h;omega
    | succ i =>
      rw [h] at ready
      exact loop he ok ha ready (by rw [Nat.zero_add,← h];rfl) (by omega)
  obtain ⟨z,walk,post⟩ := go
  exact ⟨z,t8 _ _ (t9 _ _ (t10 _ _ (t11 _ _ walk))),post⟩


def shortLog (e : Env) (a : Args) : List Event :=
  [quiet e (bodyEnd a.version+7),quiet e (bodyEnd a.version+8)]

def branchLog (e : Env) (a : Args) : List Event :=
  if a.count ≤ a.processed then writeLog e (bodyEnd a.version+6) (lengthAt a) :: shortLog e a
  else quiet e 6 :: writeLog e 7 (lengthAt a) :: moveLog e a

private theorem branch {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s : State} (mem : s.mem = e.state.mem) (run : s.status = .Running)
    (pc : s.pc = pcAt e 5) (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k)
    (base : get s 0 = addr a.state) (p : get s 9 = addr a.processed)
    (loc : get s 10 + addr (low a.version) = addr (header a))
    (cnt : get s 11 = addr a.count)
    (flags : s.pstate = (AddWithCarry64 (addr a.processed) (~~~(addr a.count)) true).2) :
    Runs e m a s (quiet e 5 :: branchLog e a) := by
  let k := bodyEnd a.version
  let delta := addr ((k+1)*4)
  let b := if a.count ≤ a.processed then s.setPC (s.pc+delta) else s.advancePC
  have code : e.prog.CodeLoaded s.mem := mem.symm ▸ ha.2.loaded
  have t5 : Fragment e s b (quiet e 5) := by
    apply one ha.1 (initAt _ ⟨5,by decide⟩) code run pc rfl rfl
    · change (if ConditionHolds .CS s.pstate then s.setPC (s.pc+delta) else s.advancePC) = _
      simp only [flags,ConditionHolds,subC,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countFit he),
        Nat.mod_eq_of_lt (processedFit he),decide_eq_true_eq,b]
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩
  have ptr : get s 10 + addr (low a.version+8) = addr (lengthAt a) := by
    unfold lengthAt addr at *
    rw [BitVec.ofNat_add,← BitVec.add_assoc,loc,BitVec.ofNat_add]
  have perm (q) (h : Writable a q) : s.mem.canWrite q 1 = true := by
    rw [mem];exact (ha.2.writePerm q h).2
  have memory : s.mem.read8 = m := by rw [mem];exact funext ha.2.memory
  suffices go : Runs e m a b (branchLog e a) by
    obtain ⟨z,walk,post⟩ := go
    exact ⟨z,t5 _ _ walk,post⟩
  unfold b branchLog
  split
  next stop =>
    let c := s.setPC (s.pc+delta)
    have pc6 : c.pc = pcAt e (k+6) :=
      pcForward pc delta (by unfold delta k;generalize a.version = v;cases v <;> decide)
    obtain ⟨t,loaded,w⟩ := emit (b := c) ha code run sp (k+6) .xzr 10 (low a.version+8)
      (lengthAt a) 0 pc6 (tailAt _ ⟨6,by decide⟩) ptr rfl (by decide) (countRoom he) perm countPermit
    change Write s.mem.read8 _ _ _ at w
    rw [memory] at w
    let d := (c.setMem (c.mem.write64 (addr (lengthAt a)) (addr 0))).advancePC
    obtain ⟨z,walk,post⟩ := finish (c := d) ha run (advancePcAt (s := c.setMem _) pc6)
      loaded sp fp saved 0 (tailAt _ ⟨7,by decide⟩) (tailAt _ ⟨8,by decide⟩) (clearAll he stop w)
    exact ⟨z,t _ _ walk,post⟩
  next more =>
    have ok : a.processed < a.count := by omega
    let c := s.advancePC
    have pc6 : c.pc = pcAt e 6 := advancePcAt pc
    let d := (put c 11 (addr (remaining a))).advancePC
    have t6 : Fragment e c d (quiet e 6) := by
      apply one (s := c) ha.1 (initAt _ ⟨6,by decide⟩) code run pc6 rfl rfl
      · change e.prog.evalInst (regOp .SUB (r 11) (r 11) (r 9)) c = _
        rw [subRegStep, show get c 11 = _ from cnt,show get c 9 = _ from p,subValue ok]
      · exact Event.mk.injEq .. |>.mpr ⟨pc6,sp,rfl,rfl⟩
    have pc7 : d.pc = pcAt e 7 := advancePcAt (s := put c 11 _) pc6
    have reg : get d 11 = addr (remaining a) := by
      simp (config := {decide := true}) only [d,getNext,getPutSame]
    have same (i : Nat) (h : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 11) : get d i = get s i := by
      simp only [d,c,getNext,getPutOther _ _ _ _ h]
    have addr7 := ptr
    rw [← same 10 (by decide)] at addr7
    obtain ⟨t7,loaded,w⟩ := emit (b := d) ha code run sp 7 (r 11) 10 (low a.version+8)
      (lengthAt a) (remaining a) pc7 (initAt _ ⟨7,by decide⟩) addr7 reg
      (by have := countFit he;unfold remaining;omega) (countRoom he) perm countPermit
    change Write s.mem.read8 _ _ _ at w
    rw [memory] at w
    let f := (d.setMem (d.mem.write64 (addr (lengthAt a)) (addr (remaining a)))).advancePC
    have go : Runs e m a f (moveLog e a) := by
      apply move he ok ha loaded run (advancePcAt (s := d.setMem _) pc7) sp fp
        (fun i l u => (same i (apartReg l u (by decide))).trans (saved i l u))
        ((same 0 (by decide)).trans base) ((same 9 (by decide)).trans p)
        (by change get d 10 + _ = _;rw [same 10 (by decide),loc]) reg w
      · intro q hq
        change (s.mem.write64 (addr (lengthAt a)) (addr (remaining a))).canRead q 1 = true
        have hp : s.mem.canRead q 1 = true := by rw [mem];exact ha.2.readPerm q (.inl hq)
        simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] at hp ⊢
        exact ⟨hp.1,isLazyFree_write64_false _ _ _ _ hp.2⟩
      · intro q hq
        change (s.mem.write64 (addr (lengthAt a)) (addr (remaining a))).canWrite q 1 = true
        simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using perm q hq
    obtain ⟨z,walk,post⟩ := go
    exact ⟨z,t6 _ _ (t7 _ _ walk),post⟩


def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) : List Event :=
  readLog e 0 a.request :: quiet e 1 ::
  (if a.processed = 0 then shortLog e a
   else quiet e 2 :: readLog e 3 (lengthAt a) :: quiet e 4 :: quiet e 5 :: branchLog e a)


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s := e.state
  have pc : s.pc = pcAt e 0 := by simpa [s,pcAt,ha.1.offset] using ha.2.pc
  have base : get s 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have arg : get s 1 = addr a.request := ha.2.argRegs 1 (by simp [argsList])
  have mem : s.mem.read8 = m := funext ha.2.memory
  have can : s.mem.canRead (addr a.request) 8 = true :=
    canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
      (.inr (addr_within_sub he.requestFit (by decide : 0+8 ≤ 8) hj)))
  let b := (put s 9 (addr a.processed)).advancePC
  have t0 : Fragment e s b (readLog e 0 a.request) :=
    loadWord (s := s) (d := 9) (b := 1) (off := 0) ha.1 ha.2.loaded ha.2.running rfl pc
      (initAt _ ⟨0,by decide⟩) (by rw [arg];exact BitVec.add_zero _) can (by rw [mem,he.input])
  have pb : b.pc = pcAt e 1 := advancePcAt (s := put s 9 _) pc
  let k := bodyEnd a.version
  let delta := addr ((k+6)*4)
  let c := if a.processed = 0 then b.setPC (b.pc+delta) else b.advancePC
  have reg : get b 9 = addr a.processed := by
    simp (config := {decide := true}) only [b,getNext,getPutSame]
  have t1 : Fragment e b c (quiet e 1) := by
    apply one (s := b) ha.1 (initAt _ ⟨1,by decide⟩) ha.2.loaded ha.2.running pb rfl rfl
    · change e.prog.evalInst (.cbz .W64 false (r 9) delta) b = _
      change b.readReg64 (r 9) = _ at reg
      have eq : addr a.processed = 0#64 ↔ a.processed = 0 := by
        constructor
        · intro h
          have hh := congrArg BitVec.toNat h
          change a.processed % 2^64 = 0 at hh
          rwa [Nat.mod_eq_of_lt (processedFit he)] at hh
        · intro h;rw [h]
      simp [Program.evalInst,execInstWithSvc,State.readReg,reg,beq_iff_eq,c,eq]
    · exact Event.mk.injEq .. |>.mpr ⟨pb,rfl,rfl,rfl⟩
  have saved (j : Nat) (l : 18 ≤ j) (u : j ≤ 30) : get b j = get e.state j := by
    simp only [b,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18))];rfl
  unfold footprint
  by_cases zero : a.processed = 0
  · rw [ite_eq_left zero]
    simp only [c,ite_eq_left zero] at t1
    have pos : (b.setPC (b.pc+delta)).pc = pcAt e (k+7) :=
      pcForward pb delta (by unfold delta k;generalize a.version = v;cases v <;> decide)
    have good : Post m a 0 s.mem.read8 := by rw [mem];exact keepAll he zero
    obtain ⟨z,walk,post⟩ := finish (c := b.setPC (b.pc+delta)) ha ha.2.running pos ha.2.loaded
      rfl rfl saved 0 (tailAt _ ⟨7,by decide⟩) (tailAt _ ⟨8,by decide⟩) good
    exact ⟨z,t0 _ _ (t1 _ _ walk),post⟩
  rw [ite_eq_right zero]
  simp only [c,ite_eq_right zero] at t1
  let d := b.advancePC
  have pd : d.pc = pcAt e 2 := advancePcAt pb
  let f := (put d 10 (get d 0 + addr (offset a.version / 4096 * 4096))).advancePC
  have t2 : Fragment e d f (quiet e 2) :=
    one (s := d) ha.1 (initAt _ ⟨2,by decide⟩) ha.2.loaded ha.2.running pd rfl rfl
      (pageStep _ _ a.version) (Event.mk.injEq .. |>.mpr ⟨pd,rfl,rfl,rfl⟩)
  have pf : f.pc = pcAt e 3 := advancePcAt (s := put d 10 _) pd
  have loc : get f 10 + addr (low a.version) = addr (header a) := by
    simp (config := {decide := true}) only [f,d,b,getNext,getPutSame,getPutOther,base,← BitVec.ofNat_add]
    unfold header low
    rw [Nat.add_assoc,show offset a.version / 4096 * 4096 + offset a.version % 4096 = offset a.version by omega]
  have ptr : get f 10 + addr (low a.version+8) = addr (lengthAt a) := by
    unfold lengthAt addr at *
    rw [BitVec.ofNat_add,← BitVec.add_assoc,loc,BitVec.ofNat_add]
  have read : f.mem.canRead (addr (lengthAt a)) 8 = true := by
    unfold lengthAt header
    rw [Nat.add_assoc]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
      (.inl (addr_within_sub he.stateFit (show offset a.version+8+8 ≤ a.stateBytes from headerWithin he) hj)))
  let g := (put f 11 (addr a.count)).advancePC
  have t3 : Fragment e f g (readLog e 3 (lengthAt a)) :=
    loadWord (s := f) (d := 11) ha.1 ha.2.loaded ha.2.running rfl pf (initAt _ ⟨3,by decide⟩)
      ptr read (by change u64At s.mem.read8 _ = _;rw [mem,he.length])
  have pg : g.pc = pcAt e 4 := advancePcAt (s := put f 11 _) pf
  let flags := (AddWithCarry64 (addr a.processed) (~~~(addr a.count)) true).2
  let h := (g.setPState flags).advancePC
  have t4 : Fragment e g h (quiet e 4) := by
    apply one (s := g) ha.1 (initAt _ ⟨4,by decide⟩) ha.2.loaded ha.2.running pg rfl rfl
    · change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 11)) g = _
      rw [cmpStep]
      simp (config := {decide := true}) only [h,flags,g,f,d,getNext,getPutSame,getPutOther,reg]
    · exact Event.mk.injEq .. |>.mpr ⟨pg,rfl,rfl,rfl⟩
  have rest : Runs e m a h (quiet e 5 :: branchLog e a) := by
    refine branch he ha rfl ha.2.running (advancePcAt (s := g.setPState _) pg) rfl rfl ?_ ?_ ?_ ?_ ?_ rfl
    · intro j l u
      simp only [h,g,f,d,getNext,getPS,getPutOther _ _ _ _ (apartReg l u (by decide : 10 < 18)),
        getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18)),saved j l u]
    · simp (config := {decide := true}) only [h,g,f,d,b,getNext,getPS,getPutOther,base]
    · simp (config := {decide := true}) only [h,g,f,d,getNext,getPS,getPutOther,reg]
    · simp (config := {decide := true}) only [h,g,getNext,getPS,getPutOther,loc]
    · simp (config := {decide := true}) only [h,g,getNext,getPS,getPutSame]
  obtain ⟨z,walk,post⟩ := rest
  exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ (t4 _ _ walk)))),post⟩


private def Allowed (a : Args) (x : DataAccess) : Prop :=
  x = ⟨false,addr a.request,8⟩ ∨ x = ⟨false,addr (header a),8⟩ ∨
  x = ⟨false,addr (lengthAt a),8⟩ ∨ x = ⟨true,addr (lengthAt a),8⟩ ∨
  (∃ d, d+8 ≤ span a ∧ x = ⟨true,addr (dst a+d),8⟩) ∨
  (∃ d, a.processed < a.count ∧ d+8 ≤ span a ∧ x = ⟨false,addr (src a+d),8⟩)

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

private theorem Safe.word {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : a.processed < a.count) (le : d+8 ≤ span a) :
    Safe e a (readLog e i (src a+d) :: writeLog e (i+1) (dst a+d) :: l) (fuel+2) := by
  have w : Safe e a (writeLog e (i+1) (dst a+d) :: l) (fuel+1) :=
    h.add _ _ (fun _ hx => .inr (.inr (.inr (.inr (.inl ⟨d,le,List.mem_singleton.mp hx⟩)))))
  exact w.add _ _ (fun _ hx => .inr (.inr (.inr (.inr (.inr ⟨d,ok,le,List.mem_singleton.mp hx⟩)))))

private theorem loopSafe (e : Env) (a : Args) (ok : a.processed < a.count)
    (n left : Nat) (le : n+width a*left = span a) :
    Safe e a (loopLog e a n left) (2+14*left) := by
  induction left generalizing n with
  | zero =>
    rw [loopLog]
    exact ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  | succ j ih =>
    rw [Nat.mul_succ] at le
    have tail := ih (n+width a) (by omega)
    let k := bodyEnd a.version
    have t := (((tail.skip (k+3)).skip (k+2)).skip (k+1)).skip k
    rw [loopLog,rowLog]
    split
    next hb =>
      simp only [k,bodyEnd,hb,ite_true,ite_false] at t
      have size : width a = 40 := by simp [width,stride,hb]
      exact (((((t.word 20 (n+32) ok (by omega)).word 18 (n+24) ok (by omega)).word 16
        (n+16) ok (by omega)).word 14 (n+8) ok (by omega)).word 12 (n+0) ok
        (by omega)).extendFuel (b := 2+14*(j+1)) (by omega)
    next hb =>
      simp only [k,bodyEnd,hb,ite_true,ite_false] at t
      have size : width a = 24 := by simp [width,stride,hb]
      exact (((t.word 16 (n+16) ok (by omega)).word 14 (n+8) ok (by omega)).word 12
        (n+0) ok (by omega)).extendFuel (b := 2+14*(j+1)) (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have short : Safe e a (shortLog e a) 2 :=
    ⟨by simp [shortLog,quiet],rfl,by simp [shortLog,quiet],by simp [shortLog]⟩
  have br : Safe e a (branchLog e a) (8+14*remaining a) := by
    rw [branchLog]
    split
    next =>
      exact (short.add _ _ (fun _ hx => .inr (.inr (.inr (.inl
        (List.mem_singleton.mp hx)))))).extendFuel (by omega)
    next more =>
      have tail := loopSafe e a (by omega) 0 (remaining a) (by rw [Nat.zero_add];rfl)
      have t := ((tail.skip 11).skip 10).skip 9
      have u := t.add 8 [⟨false,addr (header a),8⟩] (fun _ hx => .inr (.inl (List.mem_singleton.mp hx)))
      have v := u.add 7 [⟨true,addr (lengthAt a),8⟩] (fun _ hx =>
        .inr (.inr (.inr (.inl (List.mem_singleton.mp hx)))))
      exact (v.skip 6).extendFuel (by omega)
  rw [footprint]
  unfold stepBound
  split
  next =>
    exact ((short.skip 1).add 0 _ (fun _ hx => .inl (List.mem_singleton.mp hx))).extendFuel (by omega)
  next =>
    have t := ((br.skip 5).skip 4).add 3 [⟨false,addr (lengthAt a),8⟩]
      (fun _ hx => .inr (.inr (.inl (List.mem_singleton.mp hx))))
    exact (((t.skip 2).skip 1).add 0 _ (fun _ hx => .inl (List.mem_singleton.mp hx))).extendFuel (by omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have bounds := sizes he
  have room := headerWithin he
  have j8 := List.mem_range.mp hj
  rcases hs.accesses _ hx with rfl|rfl|rfl|rfl|⟨d,hd,rfl⟩|⟨d,ok,hd,rfl⟩
  · exact Or.inr (addr_within_sub he.requestFit (by decide : 0+8 ≤ 8) j8)
  · exact Or.inl (addr_within_sub he.stateFit (show offset a.version+8 ≤ a.stateBytes by omega) j8)
  · change Readable a (addr (a.state+offset a.version+8)+addr j)
    rw [Nat.add_assoc]
    exact Or.inl (addr_within_sub he.stateFit (show offset a.version+8+8 ≤ a.stateBytes by omega) j8)
  · exact Or.inl (addr_within_sub (countRoom he) (by decide : 0+8 ≤ 8) j8)
  · have hf : Fits (dst a) (span a) := by have := spanBound a;unfold Fits;omega
    exact Or.inr (addr_within_sub hf hd j8)
  · obtain ⟨l,u,_⟩ := srcLayout he ok
    have h := addr_within_sub (show Fits (src a) (span a) by unfold Fits;omega) hd j8
    apply Or.inl
    change Within a.state a.stateBytes (addr (src a+d)+BitVec.ofNat 64 j)
    unfold Within at h ⊢
    omega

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
      simp only [rowLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,shortLog,branchLog,moveLog,same,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.WithdrawalQueue.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sample0Args : Args := ⟨.smallPartial, 0x2000038, 0x2100000, 0x3000, 0x3000, 0, 0⟩
private def sample0Base : Lantern.Reference.Address := 0x37b040
private def sample0Prog : Program := .ofWords sample0Base (words .smallPartial).toList
private def sample0Data (_p : Lantern.Reference.Address) : BitVec 8 := if _p = 0x2002901 then 0x30 else 0
private def sample0Mem : Arm64.Memory := {
  cells := fun p => if sample0Base.toNat ≤ p.toNat ∧ p.toNat < sample0Base.toNat + 108 then
    some (some Perm.rx, (sample0Prog).code[(p - sample0Base).toNat]!)
    else some (some Perm.rw, sample0Data p)
}
private def sample0Env : Env := {
  state := {
    pc := sample0Base
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sample0Args.state)).write 1 (addr sample0Args.request)
    mem := (sample0Mem)
    status := .Running
  }
  prog := (sample0Prog)
  base := sample0Base
  textBytes := 108
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sample0Loaded : (sample0Prog).CodeLoaded (sample0Mem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 108 at hi
  have hp : (sample0Base + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sample0Base.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sample0Base + addr i - sample0Base).toNat = i := by
    rw [show sample0Base + addr i - sample0Base = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sample0Mem).cells (sample0Base + addr i) = some (some Perm.rx, (sample0Prog).code[i]) := by
    simp only [sample0Mem, hp, show sample0Base.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 108),
      getElem!_pos (sample0Prog).code i hi]
  change (sample0Mem).read8 (sample0Base + addr i) = _ ∧ (sample0Mem).perm (sample0Base + addr i) = some Perm.rx ∧
    (sample0Mem).isLazyFree (sample0Base + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem sample0Perm (q : Lantern.Reference.Address) (hq : 0x37b040 + 108 ≤ q.toNat) :
    (sample0Mem).canRead q 1 = true ∧ (sample0Mem).canWrite q 1 = true := by
  have hc : (sample0Mem).cells q = some (some Perm.rw, sample0Data q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity0 : ∃ e m a, (specialize false).entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sample0Env), (sample0Mem).read8, sample0Args, ⟨?_,rfl⟩, ?_⟩
  · change Entry (sample0Mem).read8 sample0Args
    constructor
    all_goals try intro _
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := (sample0Loaded)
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
    · intro q hq h
      change (0x2002908 ≤ q.toNat ∧ q.toNat < 0x2002910) ∨ (0x2003038 ≤ q.toNat ∧ q.toNat < 0x2003038) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2003038) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) at hq
      exact ((sample0Perm) q (by omega)).1
    · intro q hq
      change (0x2002908 ≤ q.toNat ∧ q.toNat < 0x2002910) ∨ (0x2003038 ≤ q.toNat ∧ q.toNat < 0x2003038) at hq
      exact (sample0Perm) q (by omega)

private def sample1Args : Args := ⟨.smallBuilder, 0x2000038, 0x2100000, 0x3000, 0x3000, 0, 0⟩
private def sample1Base : Lantern.Reference.Address := 0x37b040
private def sample1Prog : Program := .ofWords sample1Base (words .smallBuilder).toList
private def sample1Data (_p : Lantern.Reference.Address) : BitVec 8 := if _p = 0x2002d51 then 0x30 else 0
private def sample1Mem : Arm64.Memory := {
  cells := fun p => if sample1Base.toNat ≤ p.toNat ∧ p.toNat < sample1Base.toNat + 124 then
    some (some Perm.rx, (sample1Prog).code[(p - sample1Base).toNat]!)
    else some (some Perm.rw, sample1Data p)
}
private def sample1Env : Env := {
  state := {
    pc := sample1Base
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sample1Args.state)).write 1 (addr sample1Args.request)
    mem := (sample1Mem)
    status := .Running
  }
  prog := (sample1Prog)
  base := sample1Base
  textBytes := 124
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sample1Loaded : (sample1Prog).CodeLoaded (sample1Mem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 124 at hi
  have hp : (sample1Base + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sample1Base.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sample1Base + addr i - sample1Base).toNat = i := by
    rw [show sample1Base + addr i - sample1Base = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sample1Mem).cells (sample1Base + addr i) = some (some Perm.rx, (sample1Prog).code[i]) := by
    simp only [sample1Mem, hp, show sample1Base.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 124),
      getElem!_pos (sample1Prog).code i hi]
  change (sample1Mem).read8 (sample1Base + addr i) = _ ∧ (sample1Mem).perm (sample1Base + addr i) = some Perm.rx ∧
    (sample1Mem).isLazyFree (sample1Base + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem sample1Perm (q : Lantern.Reference.Address) (hq : 0x37b040 + 124 ≤ q.toNat) :
    (sample1Mem).canRead q 1 = true ∧ (sample1Mem).canWrite q 1 = true := by
  have hc : (sample1Mem).cells q = some (some Perm.rw, sample1Data q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity1 : ∃ e m a, (specialize true).entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sample1Env), (sample1Mem).read8, sample1Args, ⟨?_,rfl⟩, ?_⟩
  · change Entry (sample1Mem).read8 sample1Args
    constructor
    all_goals try intro _
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := (sample1Loaded)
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
    · intro q hq h
      change (0x2002d58 ≤ q.toNat ∧ q.toNat < 0x2002d60) ∨ (0x2003038 ≤ q.toNat ∧ q.toNat < 0x2003038) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2003038) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100008) at hq
      exact ((sample1Perm) q (by omega)).1
    · intro q hq
      change (0x2002d58 ≤ q.toNat ∧ q.toNat < 0x2002d60) ∨ (0x2003038 ≤ q.toNat ∧ q.toNat < 0x2003038) at hq
      exact (sample1Perm) q (by omega)

end Lantern.ARM64.WithdrawalQueue
