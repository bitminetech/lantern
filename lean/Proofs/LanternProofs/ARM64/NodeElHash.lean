import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeElHash
import LanternModels.ARM64.lantern_node_el_hashImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeElHash

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeElHash
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 17

def words (_p : Preset) := lantern_node_el_hash.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

private abbrev combine : Instr := .logicalShift .W64 .ORR (r 9) (r 9) (r 10) .LSL 0
private abbrev chooseBase (n : BitVec 12) := immOp .ADD 11 0 n
private abbrev copyIn (i : Nat) := loadOff 9 11 (addr i)
private abbrev copyOut (i : Nat) := publish (r 9) 2 (addr i)
private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op

private theorem decoded (p : Preset) (i : Fin 4) :
    Enc p (7+2*i.val) (copyIn (8*i.val)) ∧ Enc p (7+2*i.val+1) (copyOut (8*i.val)) := by
  cases p <;> decide +revert

private theorem endpoints (p : Preset) :
    Enc p 0 (loadOff 9 1 (addr 0)) ∧ Enc p 1 (loadOff 10 1 (addr 8)) ∧
    Enc p 2 (immOp .SUB 9 9 7) ∧ Enc p 3 combine ∧ Enc p 4 (chooseBase 176) ∧
    Enc p 5 (.cbz .W64 true (r 9) 8) ∧ Enc p 6 (chooseBase 224) ∧
    Enc p 15 (movZ 0 0) ∧ Enc p 16 retInst := by cases p <;> decide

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



private theorem predStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 9 9 7) s = (put s 9 (get s 9 - 7#64)).advancePC := by
  change (put s 9 (AddWithCarry64 (get s 9) (~~~7#64) true).1).advancePC = _
  rw [subResult]

private theorem baseStep (p : Program) (s : State) (n : BitVec 12) :
    p.evalInst (chooseBase n) s = (put s 11 (get s 0 + n.zeroExtend 64)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 0) (n.zeroExtend 64) false).1).advancePC = _
  rw [addWithCarry64_false_res]

private theorem combineStep (p : Program) (s : State) :
    p.evalInst combine s = (put s 9 (get s 9 ||| get s 10)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,combine,State.writeReg,State.readReg,
    evalLogical,shiftVal,shift64,put,r,argReg];rfl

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



private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i pc : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e pc
  copied : Copied m a s.mem.read8 i
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  base : get s 11 = addr (src a)
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Within a.node 256 q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private theorem pair {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s : State} {i pc : Nat} (h : Ready e m a i pc s)
    (le : i+8 ≤ 32) (al : i % 8 = 0)
    (op : Enc a.preset pc (copyIn i))
    (op' : Enc a.preset (pc+1) (copyOut i)) :
    ∃ b, Ready e m a (i+8) (pc+2) b ∧ ∀ l, Runs e m a b l →
      Runs e m a s (readLog e pc (src a+field i) :: writeLog e (pc+1) (a.out+i) :: l) := by
  have loc : get s 11 + addr (field i) = addr (src a+field i) := by
    rw [h.base,← BitVec.ofNat_add]
  have access : s.mem.canRead (get s 11 + addr (field i)) 8 = true := by
    rw [loc]
    exact canRead8_of_canRead1 _ _ (fun _ hj =>
      h.read _ (sourceWithin (addr_within_sub (srcFit he) le hj)))
  have word : s.mem.read64 (addr (src a+field i)) = addr (u64At m (src a+field i)) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),equalWord he h.copied le,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetCurrentEpoch.u64At_lt _ _)]
  let val := addr (u64At m (src a+field i))
  let t := (put s 9 val).advancePC
  have load : Fragment e s t (readLog e pc (src a+field i)) := by
    apply one ha.1 op h.code h.running h.pcEq
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ access,loc,word]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pcEq,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  have ptr : get t 2 + addr i = addr (a.out+i) := by
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.out,← BitVec.ofNat_add]
  have vt : get t 9 = val := by simp (config := {decide := true}) only [t,getNext,getPutSame]
  have pc1 : t.pc = pcAt e (pc+1) := advancePcAt (s := put s 9 _) h.pcEq
  obtain ⟨store,code,w⟩ := emit ha (b := t) h.code h.running h.sp (pc+1) (r 9) 2 i
    (a.out+i) (u64At m (src a+field i)) pc1 op' ptr vt (GetCurrentEpoch.u64At_lt _ _)
    (wordBounds he le al).2.2.1 h.write (allow le)
  let b := (t.setMem (t.mem.write64 (addr (a.out+i)) val)).advancePC
  have base : get t 11 = get s 11 := by simp (config := {decide := true}) only [t,getNext,getPutOther]
  have out : get t 2 = get s 2 := by simp (config := {decide := true}) only [t,getNext,getPutOther]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get t k = get e.state k := by
    simp only [t,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18))]
    exact h.saved k lo up
  refine ⟨b,⟨code,h.running,advancePcAt (s := t.setMem _) pc1,extend he h.copied al le w,h.sp,h.fp,
    base.trans h.base,out.trans h.out,saved,?_,?_⟩,fun _ tail => ?_⟩
  · intro q hq
    change (s.mem.write64 (addr (a.out+i)) val).canRead q 1 = true
    have hp := h.read q hq
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] at hp ⊢
    exact ⟨hp.1,isLazyFree_write64_false _ _ _ _ hp.2⟩
  · intro q hq
    change (s.mem.write64 (addr (a.out+i)) val).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using h.write q hq
  · obtain ⟨f,walk,post⟩ := tail
    exact ⟨f,load _ _ (store _ _ walk),post⟩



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


def copyLog (e : Env) (a : Args) :=
  readLog e 7 (src a+0) :: writeLog e 8 (a.out+0) ::
  readLog e 9 (src a+8) :: writeLog e 10 (a.out+8) ::
  readLog e 11 (src a+16) :: writeLog e 12 (a.out+16) ::
  readLog e 13 (src a+24) :: writeLog e 14 (a.out+24) ::

  [quiet e 15,quiet e 16]

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.query+0) :: readLog e 1 (a.query+8) :: quiet e 2 :: quiet e 3 ::
    quiet e 4 :: quiet e 5 :: (if parent a then quiet e 6 :: copyLog e a else copyLog e a)

private theorem copy {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s : State} (H0 : Ready e m a 0 7 s) :
    Runs e m a s (copyLog e a) := by
  have op0 := decoded a.preset ⟨0,by decide⟩
  obtain ⟨b0,H1,step0⟩ := pair he ha H0 (by decide) (by decide) op0.1 op0.2
  have op1 := decoded a.preset ⟨1,by decide⟩
  obtain ⟨b1,H2,step1⟩ := pair he ha H1 (by decide) (by decide) op1.1 op1.2
  have op2 := decoded a.preset ⟨2,by decide⟩
  obtain ⟨b2,H3,step2⟩ := pair he ha H2 (by decide) (by decide) op2.1 op2.2
  have op3 := decoded a.preset ⟨3,by decide⟩
  obtain ⟨b3,H4,step3⟩ := pair he ha H3 (by decide) (by decide) op3.1 op3.2

  have last := finish (c := b3) ha H4.running H4.pcEq H4.code H4.sp H4.fp H4.saved 0
    (by cases a.preset <;> decide) (by cases a.preset <;> decide) (after he H4.copied)
  exact step0 _ (step1 _ (step2 _ (step3 _ last)))

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc

  have base : get s0 0 = addr a.node := ha.2.argRegs 0 (by simp [argsList])
  have query : get s0 1 = addr a.query := ha.2.argRegs 1 (by simp [argsList])
  have out : get s0 2 = addr a.out := ha.2.argRegs 2 (by simp [argsList])
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,_,_⟩ := endpoints a.preset

  have loc0 : get s0 1 + addr 0 = addr (a.query+0) := by
    simp (config := {decide := true}) only [query,← BitVec.ofNat_add]
  have access0 : s0.mem.canRead (get s0 1 + addr 0) 8 = true := by
    rw [loc0]
    exact canRead8_of_canRead1 _ _ (fun _ hj =>
      ha.2.readPerm _ (Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 16) hj)))
  have word0 : s0.mem.read64 (addr (a.query+0)) = addr a.fork := by
    apply BitVec.eq_of_toNat_eq
    rw [show s0.mem = e.state.mem from rfl,read64_toNat_eq_u64At _ _ ha.2.memory,
      ← he.forkEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetMaxPayloadGasLimit.u64At_lt _ _)]
    rfl
  let s1 := (put s0 9 (addr a.fork)).advancePC
  have t0 : Fragment e s0 s1 (readLog e 0 (a.query+0)) := by
    apply one (s := s0) ha.1 o0 ha.2.loaded ha.2.running pc0 rfl rfl
    · rw [loadField _ _ _ _ _ access0,loc0,word0]
    · exact Event.mk.injEq .. |>.mpr ⟨pc0,rfl,congrArg (fun p => [DataAccess.mk false p 8]) loc0,rfl⟩
  have pc1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 9 _) pc0

  have loc1 : get s1 1 + addr 8 = addr (a.query+8) := by
    simp (config := {decide := true}) only [s1,getNext,getPutOther,query,← BitVec.ofNat_add]
  have access1 : s1.mem.canRead (get s1 1 + addr 8) 8 = true := by
    rw [loc1]
    exact canRead8_of_canRead1 _ _ (fun _ hj =>
      ha.2.readPerm _ (Or.inr (addr_within_sub he.queryFit (by decide : 8+8 ≤ 16) hj)))
  have word1 : s1.mem.read64 (addr (a.query+8)) = addr a.full := by
    apply BitVec.eq_of_toNat_eq
    rw [show s1.mem = e.state.mem from rfl,read64_toNat_eq_u64At _ _ ha.2.memory,
      ← he.fullEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetMaxPayloadGasLimit.u64At_lt _ _)]

  let s2 := (put s1 10 (addr a.full)).advancePC
  have t1 : Fragment e s1 s2 (readLog e 1 (a.query+8)) := by
    apply one (s := s1) ha.1 o1 ha.2.loaded ha.2.running pc1 rfl rfl
    · rw [loadField _ _ _ _ _ access1,loc1,word1]
    · exact Event.mk.injEq .. |>.mpr ⟨pc1,rfl,congrArg (fun p => [DataAccess.mk false p 8]) loc1,rfl⟩
  have pc2 : s2.pc = pcAt e 2 := advancePcAt (s := put s1 10 _) pc1
  let s3 := (put s2 9 (addr a.fork - 7#64)).advancePC
  have t2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (s := s2) ha.1 o2 ha.2.loaded ha.2.running pc2 rfl rfl
    · rw [predStep]
      simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,getPutSame,base,BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨pc2,rfl,rfl,rfl⟩
  have pc3 : s3.pc = pcAt e 3 := advancePcAt (s := put s2 9 _) pc2
  let s4 := (put s3 9 ((addr a.fork - 7#64) ||| addr a.full)).advancePC
  have t3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (s := s3) ha.1 o3 ha.2.loaded ha.2.running pc3 rfl rfl
    · rw [combineStep]
      simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutOther,getPutSame,base,BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨pc3,rfl,rfl,rfl⟩
  have pc4 : s4.pc = pcAt e 4 := advancePcAt (s := put s3 9 _) pc3
  let s5 := (put s4 11 (addr (a.node+176))).advancePC
  have t4 : Fragment e s4 s5 (quiet e 4) := by
    apply one (s := s4) ha.1 o4 ha.2.loaded ha.2.running pc4 rfl rfl
    · rw [baseStep]
      simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,base,BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc4,rfl,rfl,rfl⟩
  have pc5 : s5.pc = pcAt e 5 := advancePcAt (s := put s4 11 _) pc4

  let b := if parent a then s5.advancePC else s5.setPC (s5.pc+8)
  have t5 : Fragment e s5 b (quiet e 5) := by
    apply one (s := s5) ha.1 o5 ha.2.loaded ha.2.running pc5 rfl rfl
    · have val : s5.readReg64 (r 9) = (addr a.fork - 7#64) ||| addr a.full := by
        change get s5 9 = _
        simp (config := {decide := true}) only [s5,s4,getNext,getPutOther,getPutSame]
      simp [Program.evalInst,execInstWithSvc,State.readReg,val,b,beq_iff_eq,choose he,ne_eq,ite_not]
    · exact Event.mk.injEq .. |>.mpr ⟨pc5,rfl,rfl,rfl⟩
  suffices run : Runs e m a b (if parent a then quiet e 6 :: copyLog e a else copyLog e a) by
    obtain ⟨z,w,ok⟩ := run
    exact ⟨z,t0 _ _ (t1 _ _ (t2 _ _ (t3 _ _ (t4 _ _ (t5 _ _ w))))),ok⟩
  have saved (k : Nat) (l : 18 ≤ k) (u : k ≤ 30) : get s5 k = get e.state k := by
    simp only [s5,s4,s3,s2,s1,getNext,
      getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18)),
      getPutOther _ _ _ _ (apartReg l u (by decide : 10 < 18)),
      getPutOther _ _ _ _ (apartReg l u (by decide : 9 < 18))]
    rfl
  have initial : Copied m a e.state.mem.read8 0 := by
    rw [show e.state.mem.read8 = m from funext ha.2.memory]
    exact start m a
  have dest : get s5 2 = addr a.out := by
    simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPutOther,out]
  by_cases cond : parent a
  · simp only [b,ite_eq_left cond]
    have pc6 : s5.advancePC.pc = pcAt e 6 := advancePcAt pc5
    let c := (put s5.advancePC 11 (addr (a.node+224))).advancePC
    have t6 : Fragment e s5.advancePC c (quiet e 6) := by
      apply one (s := s5.advancePC) ha.1 o6 ha.2.loaded ha.2.running pc6 rfl rfl
      · rw [baseStep]
        simp (config := {decide := true}) only [c,s5,s4,s3,s2,s1,getNext,getPutOther,base,BitVec.ofNat_add];rfl
      · exact Event.mk.injEq .. |>.mpr ⟨pc6,rfl,rfl,rfl⟩
    have ready : Ready e m a 0 7 c := by
      refine ⟨ha.2.loaded,ha.2.running,advancePcAt (s := put s5.advancePC 11 _) pc6,initial,
        rfl,rfl,?_,?_,?_,fun q h => ha.2.readPerm q (.inl h),fun q h => (ha.2.writePerm q h).2⟩
      · simp (config := {decide := true}) only [c,getNext,getPutSame,src,ite_eq_left cond]
      · simp (config := {decide := true}) only [c,getNext,getPutOther,dest]
      · intro k l u
        simp only [c,getNext,getPutOther _ _ _ _ (apartReg l u (by decide : 11 < 18)),saved k l u]
    obtain ⟨z,w,ok⟩ := copy he ha ready
    exact ⟨z,t6 _ _ w,ok⟩
  · simp only [b,ite_eq_right cond]
    apply copy he ha
    refine ⟨ha.2.loaded,ha.2.running,pcForward pc5 8 (by decide),initial,rfl,rfl,?_,dest,saved,
      fun q h => ha.2.readPerm q (.inl h),fun q h => (ha.2.writePerm q h).2⟩
    rw [getPc]
    simp (config := {decide := true}) only [s5,getNext,getPutSame,src,ite_eq_right cond]

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
      (∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.query+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (src a+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨true,addr (a.out+d),8⟩)
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by

  have ok (x : DataAccess) (hx : x ∈ (footprint e m a).flatMap Event.accesses) :
      (∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.query+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨false,addr (src a+d),8⟩) ∨
      (∃ d, d+8 ≤ 32 ∧ x = ⟨true,addr (a.out+d),8⟩) := by
    have data : List.flatMap Event.accesses (footprint e m a) =
        ⟨false,addr (a.query+0),8⟩ :: ⟨false,addr (a.query+8),8⟩ :: (copyLog e a).flatMap Event.accesses := by
      unfold footprint
      split <;> rfl
    rw [data] at hx
    simp only [copyLog,quiet,readLog,writeLog,List.flatMap_cons,List.flatMap_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx|hx|hx|hx|hx|hx|hx|hx|hx|hx
    · exact .inl ⟨0,by decide,hx⟩
    · exact .inl ⟨8,by decide,hx⟩
    · exact .inr (.inl ⟨field 0,by decide,hx⟩)
    · exact .inr (.inr ⟨0,by decide,hx⟩)
    · exact .inr (.inl ⟨field 8,by decide,hx⟩)
    · exact .inr (.inr ⟨8,by decide,hx⟩)
    · exact .inr (.inl ⟨field 16,by decide,hx⟩)
    · exact .inr (.inr ⟨16,by decide,hx⟩)
    · exact .inr (.inl ⟨field 24,by decide,hx⟩)
    · exact .inr (.inr ⟨24,by decide,hx⟩)

  refine ⟨?_,?_,ok,?_⟩
  · unfold footprint;split <;> simp [copyLog,quiet,readLog,writeLog]
  · unfold footprint;split <;> rfl
  · unfold footprint;split <;> simp [copyLog,stepBound]

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq

  rcases hs.accesses _ hx with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))
  · exact Or.inl (sourceWithin (addr_within_sub (srcFit he) hd (List.mem_range.mp hj)))
  · exact addr_within_sub he.outFits hd (List.mem_range.mp hj)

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
  simp only [footprint,copyLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeElHash.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2200000, 0x2100000, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := if _p = 0x2002891 then 0x2b else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 68 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.node)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 68
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 68 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 68),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 68 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 68 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 68))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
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
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 32 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 68 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000038 256 q ∨ Within 0x2200000 16 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 32 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.NodeElHash
