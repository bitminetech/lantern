import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodePayloadRetry
import LanternModels.ARM64.lantern_node_payload_retryImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodePayloadRetry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePayloadRetry
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 13

def words (_p : Preset) := lantern_node_payload_retry.words0

private abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

private abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op

private abbrev Stage (p : Preset) (i d : Nat) (n : BitVec 12) (v : BitVec 16) (jump : BitVec 64) :=
  Enc p i (loadOff 9 1 (addr d)) ∧ Enc p (i+1) (immOp .SUB 9 9 n) ∧
  Enc p (i+2) (.cbz .W64 true (r 9) jump) ∧ Enc p (i+3) (movZ 9 v) ∧
  Enc p (i+4) (publish (r 9) 1 (addr d)) ∧ Enc p (i+5) (loadOff 9 0 0) ∧
  Enc p (i+6) (immOp .ADD 9 9 1) ∧ Enc p (i+7) (publish (r 9) 1 (addr 128)) ∧
  Enc p (i+8) (movZ 0 0) ∧ Enc p (i+9) retInst

private theorem decoded (p : Preset) :
    Stage p 0 88 8 7 32 ∧ Stage p 10 224 4 3 24 := by cases p <;> decide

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

private theorem predStep (p : Program) (s : State) (n : BitVec 12) :
    p.evalInst (immOp .SUB 9 9 n) s = (put s 9 (get s 9 - (n.zeroExtend 64))).advancePC := by
  change (put s 9 (AddWithCarry64 (get s 9) (~~~(n.zeroExtend 64)) true).1).advancePC = _
  rw [subResult]

private theorem incStep (p : Program) (s : State) :
    p.evalInst (immOp .ADD 9 9 1) s = (put s 9 (get s 9 + 1#64)).advancePC := by
  change (put s 9 (AddWithCarry64 (get s 9) 1#64 false).1).advancePC = _
  rw [addWithCarry64_false_res]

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

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pc : Nat) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  running : s.status = .Running
  pcEq : s.pc = pcAt e pc
  memory : s.mem.read8 = m
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  base : get s 0 = addr a.slot
  out : get s 1 = addr a.block
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true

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

private def checkLog (e : Env) (a : Args) (i d : Nat) :=
  [readLog e i (a.block+d),quiet e (i+1),quiet e (i+2)]

private def updateLog (e : Env) (a : Args) (i d : Nat) :=
  [quiet e (i+3),writeLog e (i+4) (a.block+d),readLog e (i+5) a.slot,
   quiet e (i+6),writeLog e (i+7) (a.block+128),quiet e (i+8),quiet e (i+9)]

private def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  checkLog e a 0 88 ++ (if a.status = 8 then updateLog e a 0 88 else
    checkLog e a 10 224 ++ (if a.envelope = 4 then updateLog e a 10 224 else [quiet e 18,quiet e 19]))

private theorem afterMem (s : State) (mem : Arm64.Memory) (k : Nat) :
    get (s.setMem mem).advancePC k = get s k := rfl

private theorem schedule {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {u : State} {i d : Nat}
    {n : BitVec 12} {v : BitVec 16} {jump : BitVec 64} (op : Stage a.preset i d n v jump)
    (hd : d = 88 ∨ d = 224) (chosen : ref m a = some (d,v.toNat,nextSlot m a))
    (code : e.prog.CodeLoaded u.mem) (running : u.status = .Running) (sp : u.sp = e.state.sp)
    (fp : floatingState u = floatingState e.state)
    (preserved : ∀ k, 18 ≤ k → k ≤ 30 → get u k = get e.state k)
    (pc5 : u.pc = pcAt e (i+5)) (pos : get u 0 + 0 = addr a.slot) (ptr : get u 1 = addr a.block)
    (w' : Write m (a.block+d) v.toNat u.mem.read8)
    (perm : u.mem.canRead (get u 0 + 0) 8 = true)
    (perm7 : ∀ q, Writable a q → u.mem.canWrite q 1 = true) :
    Runs e m a u [readLog e (i+5) a.slot,quiet e (i+6),writeLog e (i+7) (a.block+128),
      quiet e (i+8),quiet e (i+9)] := by
  obtain ⟨_,_,_,_,_,o5,o6,o7,o8,o9⟩ := op
  have word : u.mem.read64 (addr a.slot) = addr (u64At m a.slot) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At u.mem u.mem.read8 (fun _ => rfl),slotPreserved he (by omega) w',
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetMaxPayloadGasLimit.u64At_lt _ _)]
  let b := (put u 9 (addr (u64At m a.slot))).advancePC
  have f5 : Fragment e u b (readLog e (i+5) a.slot) := by
    apply one (s := u) ha.1 o5 code running pc5 rfl rfl
    · rw [loadField _ _ _ _ _ perm,pos,word]
    · exact Event.mk.injEq .. |>.mpr ⟨pc5,sp,congrArg (fun p => [DataAccess.mk false p 8]) pos,rfl⟩
  have pc6 : b.pc = pcAt e (i+6) := advancePcAt (s := put u 9 _) pc5
  let c := (put b 9 (addr (nextSlot m a).toNat)).advancePC
  have f6 : Fragment e b c (quiet e (i+6)) := by
    apply one (s := b) ha.1 o6 code running pc6 rfl rfl
    · rw [incStep]
      simp (config := {decide := true}) only [c,b,getNext,getPutSame,retryEq]
    · exact Event.mk.injEq .. |>.mpr ⟨pc6,sp,rfl,rfl⟩
  have pc7 : c.pc = pcAt e (i+7) := advancePcAt (s := put b 9 _) pc6
  have dst7 : get c 1 + addr 128 = addr (a.block+128) := by
    simp (config := {decide := true}) only [c,b,getNext,getPutOther,ptr,addr,BitVec.ofNat_add]
  have val7 : c.readReg64 (r 9) = addr (nextSlot m a).toNat := by
    change get c 9 = _
    simp (config := {decide := true}) only [c,getNext,getPutSame]
  obtain ⟨f7,code',w7⟩ := emit (b := c) ha code running sp (i+7) (r 9) 1 128 (a.block+128)
    _ pc7 o7 dst7 val7 (nextSlot m a).toBitVec.isLt (fitAt he (by decide)) perm7 (allow (by decide))
  let z := (c.setMem (c.mem.write64 (addr (a.block+128)) (addr (nextSlot m a).toNat))).advancePC
  have pc8 : z.pc = pcAt e (i+8) := advancePcAt (s := c.setMem _) pc7
  have saved (k : Nat) (l : 18 ≤ k) (r : k ≤ 30) : get z k = get e.state k := by
    unfold z
    rw [afterMem]
    simp only [c,b,getNext,getPutOther _ _ _ _ (apartReg l r (by decide : 9 < 18))]
    exact preserved k l r
  obtain ⟨f,walk,ok⟩ := finish (c := z) ha running pc8 code' sp fp saved 0 o8 o9
    (updated he hd chosen w' w7)
  exact ⟨f,f5 _ _ (f6 _ _ (f7 _ _ walk)),ok⟩

private theorem update {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s : State} {i d : Nat}
    {n : BitVec 12} {v : BitVec 16} {jump : BitVec 64} (op : Stage a.preset i d n v jump)
    (hd : d = 88 ∨ d = 224) (chosen : ref m a = some (d,v.toNat,nextSlot m a))
    (h : Ready e m a (i+3) s) : Runs e m a s (updateLog e a i d) := by
  have ops := op
  obtain ⟨_,_,_,o3,o4,o5,o6,o7,o8,o9⟩ := op
  let t := (put s 9 (v.zeroExtend 64)).advancePC
  have f3 : Fragment e s t (quiet e (i+3)) :=
    one ha.1 o3 h.code h.running h.pcEq rfl rfl (movZStep _ _ _ _)
      (Event.mk.injEq .. |>.mpr ⟨h.pcEq,h.sp,rfl,rfl⟩)
  have pc4 : t.pc = pcAt e (i+4) := advancePcAt (s := put s 9 _) h.pcEq
  have dst : get t 1 = addr a.block := by
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.out]
  have val : t.readReg64 (r 9) = addr v.toNat := by
    change get t 9 = _
    simp (config := {decide := true}) only [t,getNext,getPutSame]
    apply BitVec.eq_of_toNat_eq
    simp [addr]
  have bound : v.toNat < 2^64 := by have := v.isLt;omega
  let u := (t.setMem (t.mem.write64 (addr (a.block+d)) (addr v.toNat))).advancePC
  obtain ⟨f4,code,w⟩ := emit (b := t) ha h.code h.running h.sp (i+4) (r 9) 1 d (a.block+d)
    v.toNat pc4 o4 (by simp only [dst,addr,BitVec.ofNat_add]) val bound (fitAt he (by omega)) h.write (allow (by omega))
  have w' : Write m (a.block+d) v.toNat u.mem.read8 := by
    rw [← h.memory]
    exact w
  have pc5 : u.pc = pcAt e (i+5) := advancePcAt (s := t.setMem _) pc4
  have pos : get u 0 + 0 = addr a.slot := by
    change get t 0 + 0 = _
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.base]
    exact BitVec.add_zero _
  have perm : u.mem.canRead (get u 0 + 0) 8 = true := by
    rw [pos]
    apply canRead8_of_canRead1
    intro j hj
    have hp := h.read _ (.inl (addr_within_sub he.slotFit (by decide : 0+8 ≤ 8) hj))
    change (s.mem.write64 (addr (a.block+d)) (addr v.toNat)).canRead _ 1 = true
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] at hp ⊢
    exact ⟨hp.1,isLazyFree_write64_false _ _ _ _ hp.2⟩
  have saved (k : Nat) (l : 18 ≤ k) (r : k ≤ 30) : get u k = get e.state k := by
    unfold u
    rw [afterMem]
    simp only [t,getNext,getPutOther _ _ _ _ (apartReg l r (by decide : 9 < 18))]
    exact h.saved k l r
  have perm7 (q) (hq : Writable a q) : u.mem.canWrite q 1 = true := by
    change (s.mem.write64 (addr (a.block+d)) (addr v.toNat)).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using h.write q hq
  obtain ⟨f,walk,ok⟩ := schedule (u := u) he ha ops hd chosen
    code h.running h.sp h.fp saved pc5 pos dst w' perm perm7
  exact ⟨f,f3 _ _ (f4 _ _ walk),ok⟩

private theorem test {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s : State} {i j d value : Nat}
    {n : BitVec 12} {v : BitVec 16} {jump : BitVec 64} (op : Stage a.preset i d n v jump)
    (h : Ready e m a i s) (hd : d = 88 ∨ d = 224) (field : u64At m (a.block+d) = value)
    (eq : addr value - n.zeroExtend 64 = 0#64 ↔ value = n.toNat)
    (dist : addr (4*(i+2)) + jump = addr (4*j))
    (chosen : value = n.toNat → ref m a = some (d,v.toNat,nextSlot m a))
    (rest : List Event) (miss : value ≠ n.toNat → ∀ b, Ready e m a j b → Runs e m a b rest) :
    Runs e m a s (checkLog e a i d ++ if value = n.toNat then updateLog e a i d else rest) := by
  have pos : get s 1 + addr d = addr (a.block+d) := by simp only [h.out,addr,BitVec.ofNat_add]
  have perm : s.mem.canRead (get s 1 + addr d) 8 = true := by
    rw [pos]
    exact canRead8_of_canRead1 _ _ (fun j hj => h.read _ (.inr
      (addr_within_sub he.blockFit (by omega : d+8 ≤ 248) hj)))
  have word : s.mem.read64 (addr (a.block+d)) = addr value := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (congrFun h.memory),← field,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetMaxPayloadGasLimit.u64At_lt _ _)]
  let t := (put s 9 (addr value)).advancePC
  have f0 : Fragment e s t (readLog e i (a.block+d)) := by
    apply one (s := s) ha.1 op.1 h.code h.running h.pcEq rfl rfl
    · rw [loadField _ _ _ _ _ perm,pos,word]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pcEq,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) pos,rfl⟩
  have pc1 : t.pc = pcAt e (i+1) := advancePcAt (s := put s 9 _) h.pcEq
  let u := (put t 9 (addr value - n.zeroExtend 64)).advancePC
  have f1 : Fragment e t u (quiet e (i+1)) := by
    apply one (s := t) ha.1 op.2.1 h.code h.running pc1 rfl rfl
    · rw [predStep]
      simp (config := {decide := true}) only [u,t,getNext,getPutSame]
    · exact Event.mk.injEq .. |>.mpr ⟨pc1,h.sp,rfl,rfl⟩
  have pc2 : u.pc = pcAt e (i+2) := advancePcAt (s := put t 9 _) pc1
  let b := if value = n.toNat then u.advancePC else u.setPC (u.pc+jump)
  have f2 : Fragment e u b (quiet e (i+2)) := by
    apply one (s := u) ha.1 op.2.2.1 h.code h.running pc2 rfl rfl
    · have val : u.readReg64 (r 9) = addr value - n.zeroExtend 64 := by
        change get u 9 = _
        simp (config := {decide := true}) only [u,getNext,getPutSame]
      simp [Program.evalInst,execInstWithSvc,State.readReg,val,b,beq_iff_eq,eq,ne_eq,ite_not]
    · exact Event.mk.injEq .. |>.mpr ⟨pc2,h.sp,rfl,rfl⟩
  suffices tail : Runs e m a b (if value = n.toNat then updateLog e a i d else rest) by
    obtain ⟨z,w,ok⟩ := tail
    exact ⟨z,f0 _ _ (f1 _ _ (f2 _ _ w)),ok⟩
  have saved (k : Nat) (l : 18 ≤ k) (r : k ≤ 30) : get u k = get e.state k := by
    simp only [u,t,getNext,getPutOther _ _ _ _ (apartReg l r (by decide : 9 < 18))]
    exact h.saved k l r
  have base : get u 0 = addr a.slot := by
    simp (config := {decide := true}) only [u,t,getNext,getPutOther,h.base]
  have out : get u 1 = addr a.block := by
    simp (config := {decide := true}) only [u,t,getNext,getPutOther,h.out]
  by_cases hit : value = n.toNat
  · simp only [b,ite_eq_left hit]
    exact update he ha op hd (chosen hit) ⟨h.code,h.running,advancePcAt pc2,h.memory,h.sp,h.fp,
      base,out,saved,h.read,h.write⟩
  · simp only [b,ite_eq_right hit]
    exact miss hit _ ⟨h.code,h.running,pcForward pc2 jump dist,h.memory,h.sp,h.fp,
      base,out,saved,h.read,h.write⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc

  have h : Ready e m a 0 s0 := ⟨ha.2.loaded,ha.2.running,pc0,funext ha.2.memory,rfl,rfl,
    ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 1 (by simp [argsList]),
    fun _ _ _ => rfl,ha.2.readPerm,fun q h => (ha.2.writePerm q h).2⟩
  obtain ⟨left,right⟩ := decoded a.preset
  refine test (j := 10) he ha left h (.inl rfl) he.statusEq (blockEq he) rfl ?_
    (checkLog e a 10 224 ++ if a.envelope = 4 then updateLog e a 10 224 else [quiet e 18,quiet e 19]) ?_
  · intro hit
    rw [casesEq he,ite_eq_left (show a.status = 8 from hit)]
    rfl
  intro hb t ht
  refine test (j := 18) he ha right ht (.inr rfl) he.envelopeEq (envelopeEq he) rfl ?_
    [quiet e 18,quiet e 19] ?_
  · intro hit
    rw [casesEq he,ite_eq_right (show a.status ≠ 8 from hb),ite_eq_left (show a.envelope = 4 from hit)]
    rfl
  intro hen b h'
  obtain ⟨_,_,_,_,_,_,_,_,zero,ret⟩ := right
  apply finish ha h'.running h'.pcEq h'.code h'.sp h'.fp h'.saved 0 zero ret
  rw [h'.memory]
  exact unchanged he hb hen

private def Access (a : Args) (w : Bool) (p : Lantern.Reference.Address) : Prop :=
  ∀ j : Nat, j < 8 → if w then Writable a (p + addr j) else Readable a (p + addr j)

private theorem withinBlock {b n off j : Nat} (hf : Fits b n) (ho : off+8 ≤ n) (hj : j < 8) :
    Within b n (addr (b+off) + addr j) := by
  unfold Fits at hf
  unfold Within addr
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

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

  have get (i : Nat) (hi : i+8 ≤ 248) : Access a false (addr (a.block + i)) :=
    fun _ hj => Or.inr (withinBlock he.blockFit hi hj)
  have put (i : Nat) (hi : i+8 ≤ 248) : Access a true (addr (a.block + i)) :=
    fun _ hj => withinBlock he.blockFit hi hj
  have slot : Access a false (addr a.slot) :=
    fun _ hj => Or.inl (withinBlock he.slotFit (by decide : 0+8 ≤ 8) hj)
  have last (k j : Nat) : Safe e a [quiet e k,quiet e j] 2 :=
    ⟨by simp [quiet],rfl,by simp [quiet],by simp⟩
  have hit (i d : Nat) (hd : d+8 ≤ 248) : Safe e a (updateLog e a i d) 7 := by
    have retry := ((last (i+8) (i+9)).store (i+7) _ (put 128 (by decide))).skip (i+6)
    exact ((retry.load (i+5) _ slot).store (i+4) _ (put d hd)).skip (i+3)
  have endLog : Safe e a (if a.envelope = 4 then updateLog e a 10 224 else [quiet e 18,quiet e 19]) 7 := by
    split
    · exact hit 10 224 (by decide)
    · exact (last 18 19).extendFuel (by decide)
  have middle : Safe e a (if a.status = 8 then updateLog e a 0 88 else
      checkLog e a 10 224 ++ if a.envelope = 4 then updateLog e a 10 224 else [quiet e 18,quiet e 19]) 10 := by
    split
    · exact (hit 0 88 (by decide)).extendFuel (by decide)
    · exact ((endLog.skip 12).skip 11).load 10 _ (get 224 (by decide))
  exact ((middle.skip 2).skip 1).load 0 _ (get 88 (by decide))

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq

  exact hs.accesses _ hx j (List.mem_range.mp hj)

private theorem guarantee (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (t : State) (trace : List Event) (hs : Safe e a trace (stepBound m a))
    (ok : Post m a (project e t trace).status (project e t trace).after) :
    spec.Guarantees .arm64 stepBound (stack e) m a (project e t trace) := by
  refine ⟨ok.1, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => ok.2 q hq,
    fun bad _ _ => (bad ok.1.1).elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  obtain ⟨t,walk,retOk,post⟩ := execution e m a he ha
  let l := footprint e m a
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, hr⟩ := ex
  obtain ⟨hf,ht⟩ := DWalk.unique hw walk
  have proj : run = project e t l := by rw [hr,hf,ht]
  exact ⟨proj.symm ▸ guarantee e m a he t l (safety e m a he) post,hf.symm ▸ retOk⟩

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  simp only [footprint,checkLog,updateLog,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodePayloadRetry.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2100000, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 80 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.slot)).write 1 (addr sampleArgs.block)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 80
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 80 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 80),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 80 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80))]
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 248 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000038 8 q ∨ Within 0x2100000 248 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 248 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.NodePayloadRetry
