import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ProcessEth1DataReset
import LanternModels.ARM64.lantern_process_eth1_data_resetImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.ProcessEth1DataReset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProcessEth1DataReset
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


open Lantern.Reference.EpochReset (Entry argsList Write slot)
open Lantern.Reference.ComputeEpochAtSlot (log2SlotsPerEpoch)

private abbrev kind := EpochReset.Kind.votes
private abbrev dest := EpochReset.destination kind
private abbrev reset := EpochReset.reset kind
private abbrev Writable := EpochReset.Writable kind
private abbrev Post := EpochReset.Post kind
private abbrev Interim := EpochReset.Interim kind

open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 10

def words (p : Preset) := match p with
  | .mainnet => lantern_process_eth1_data_reset.words0
  | .minimal => lantern_process_eth1_data_reset.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Nat) (off : BitVec 64) : Instr := .str .X64 .xzr (.Offset (r src) off)
private abbrev low (p : Preset) : BitVec 64 := addr (EpochReset.offset kind p % 4096)
private abbrev high (p : Preset) : BitVec 12 := BitVec.ofNat 12 (EpochReset.offset kind p / 4096)
private abbrev addBase (p : Preset) : Instr := .addSubImm .W64 .ADD (r 10) (r 0) (high p) true
private abbrev bits (p : Preset) : Instr :=
  .logicalImm .W64 .AND (r 9) (r 9) (addr ((EpochReset.period kind p).toNat - 1))
private abbrev dispatch : Instr := .cbz .W64 true (r 9) 12

def instrs (p : Preset) : Array Instr :=
  #[field 9 0 48,lsr 9 9 (log2SlotsPerEpoch p),immOp .ADD 9 9 1,bits p,dispatch,
    addBase p,publish 10 (low p),publish 3 0,movZ 0 0,retInst]

theorem decoded (p : Preset) (i : Fin 10) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 40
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 10} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by cases p <;> exact i.isLt⟩]
  have ix : i.val < (words p).size := by cases p <;> exact i.isLt
  simpa only [getElem!_pos (words p) i.val ix] using decoded p i

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl



private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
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
  have hsize : e.prog.code.length = 40 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 40 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

private theorem uintRead (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 10}
    {p : Preset} (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs p)[i.val]! = false)
    (noCall : isCall (instrs p)[i.val]! = false)
    (step : e.prog.evalInst (instrs p)[i.val]! s = t)
    (observed : event (instrs p)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs p)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 0 = addr a.state
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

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

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 3)
    (hi : i < 10) (op : (instrs a.preset)[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Within a.state a.stateBytes (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc,h.mem]
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ perm,loc,h.mem,uintRead e ha]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 3)
    (hi : i < 10) (op : Instr) (hw : (instrs a.preset)[i]! = op)
    (heval : e.prog.evalInst op s = (put s dst v).advancePC)
    (hQuiet : event op s = quiet e i) (hx : isReturn op = false) (hy : isCall op = false) :
    let b := (put s dst v).advancePC
    Fragment e s b (quiet e i) ∧ Ready e a (i+1) b := by
  intro b
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [hw]
    · exact hx
    · exact hy
    · exact heval
    · exact hQuiet
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]



private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩


private theorem pageStep (p : Program) (s : State) (pr : Preset) :
    p.evalInst (addBase pr) s =
      (put s 10 (get s 0 + addr (EpochReset.offset kind pr / 4096 * 4096))).advancePC := by
  cases pr <;> simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res] <;> rfl

private theorem incStep (p : Program) (s : State) : p.evalInst (immOp .ADD 9 9 1) s =
    (put s 9 (get s 9 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem maskStep (p : Program) (s : State) (pr : Preset) : p.evalInst (bits pr) s =
    (put s 9 (get s 9 &&& addr ((EpochReset.period kind pr).toNat-1))).advancePC := by
  rfl

private theorem storeStep (p : Program) (s : State) (src : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s src + off) 8 = true) :
    p.evalInst (publish src off) s =
      (s.setMem (s.mem.write64 (get s src + off) 0)).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 src)) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  <;> rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k src p : Nat) (off : BitVec 64) (small : k < 10) (pc : b.pc = pcAt e k)
    (op : (instrs a.preset)[k]! = publish src off) (ptr : get b src + off = addr p)
    (hf : Fits p 8)
    (perm : ∀ q, Writable m a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable m a q) :
    let c := (b.setMem (b.mem.write64 (addr p) (addr 0))).advancePC
    Fragment e b c (writeLog e k p) ∧ e.prog.CodeLoaded c.mem ∧ Write b.mem.read8 p 0 c.mem.read8 := by
  intro c
  have store : e.prog.evalInst (publish src off) b = c := by
    have hc : b.mem.canWrite (get b src + off) 8 = true := by
      rw [ptr]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => perm _
        (allow _ (addr_within_sub hf (by decide : 0 + 8 ≤ 8) hj)))
    rw [storeStep _ _ _ _ hc,ptr]
    rfl
  refine ⟨?_,codeAfterStore ha.1 hf _ (fun q h => ha.2.dataApart q (allow q h)) loaded,?_,?_⟩
  · apply one (i := ⟨k,small⟩) ha.1 loaded run pc
    all_goals simp only [op]
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · exact ⟨by decide,(readLE_write64 b.mem p (addr 0) hf).trans (Nat.mod_eq_of_lt (by decide : 0 < 2^64))⟩
  · exact read8_write64_outside _ _ hf _



private def lastLog (e : Env) (a : Args) :=
  [writeLog e 7 a.out,quiet e 8,quiet e 9]

private theorem finish {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s : State)
    (pc7 : s.pc = pcAt e 7) (run : s.status = .Running) (sp : s.sp = e.state.sp)
    (fp : floatingState s = floatingState e.state)
    (regs : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k)
    (out : get s 3 = addr a.out) (loaded : e.prog.CodeLoaded s.mem)
    (perm : ∀ q, Writable m a q → s.mem.canWrite q 1 = true)
    (hw : Interim m a s.mem.read8) :
    Runs e m a s (lastLog e a) := by
  obtain ⟨st2,loaded2,z⟩ := emit ha (b := s) loaded run sp 7 3 a.out 0
    (by decide) pc7 rfl ((BitVec.add_zero _).trans out) he.outFits perm (fun _ h => Or.inl h)
  let c := (s.setMem (s.mem.write64 (addr a.out) (addr 0))).advancePC
  have pc : c.pc = pcAt e 8 := advancePcAt (s := s.setMem _) pc7
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 9 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get s k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact regs k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨9,by decide⟩) ha.1 loaded2 pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) run
    fetched (by rfl) (by rw [last]; exact run)
  have obs : e.mkEvent retInst d = quiet e 9 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 8) :=
    one (s := c) (i := ⟨8,by decide⟩) ha.1 loaded2 run pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩)
  refine ⟨f,st2 _ _ (third _ _ done),⟨⟨rfl,sp,?_,?_⟩,fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact EpochReset.after he hw z


private def clearLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 5 :: writeLog e 6 (dest m a) :: lastLog e a

private theorem clear {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (he : Entry m a) (ha : admitted e m a) (s5 : State) (H5 : Ready e a 5 s5)
    (yes : reset m a)
    (ptr : get s5 0 = addr a.state) : Runs e m a s5 (clearLog e m a) := by
  let s6 := (put s5 10 (get s5 0 + addr (EpochReset.offset kind a.preset / 4096 * 4096))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 10 (get s5 0 + addr (EpochReset.offset kind a.preset / 4096 * 4096))
    (by decide) (by decide) (addBase a.preset) rfl (by
      exact pageStep ..)
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  have loc : get s6 10 + low a.preset = addr (dest m a) := by
    simp only [s6,getNext,getPutSame _ 10 _ (by decide),ptr,low,dest,EpochReset.destination,
      EpochReset.delta,kind,ite_true,ite_false,reduceCtorEq]
    simp only [← BitVec.ofNat_add]
    apply congrArg addr
    try unfold ref
    omega
  have loaded : e.prog.CodeLoaded s6.mem := H6.mem.symm ▸ ha.2.loaded
  have perm (q) (w : Writable m a q) : s6.mem.canWrite q 1 = true := by
    rw [H6.mem];exact (ha.2.writePerm q w).2
  obtain ⟨st,loaded1,w⟩ := emit ha (b := s6) loaded H6.running H6.sp 6 10 (dest m a)
    (low a.preset) (by decide) H6.pc rfl loc (EpochReset.fits he kind)
    perm (fun _ h => Or.inr ⟨yes,h⟩)
  let s7 := (s6.setMem (s6.mem.write64 (addr (dest m a)) (addr 0))).advancePC
  have perm' (q) (allow : Writable m a q) : s7.mem.canWrite q 1 = true := by
    have ok := perm q allow
    change (s6.mem.write64 (addr (dest m a)) (addr 0)).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using ok
  have before : s6.mem.read8 = m := by rw [H6.mem];exact funext ha.2.memory
  rw [before] at w
  obtain ⟨f,hw,last⟩ := finish he ha s7 (advancePcAt (s := s6.setMem _) H6.pc)
    H6.running H6.sp H6.fp H6.saved H6.out loaded1 perm' ⟨fun _ => w,fun no => (no yes).elim⟩
  exact ⟨f,step5 _ _ (st _ _ hw),last⟩


private theorem branch (p : Program) (s : State) :
    p.evalInst dispatch s = if get s 9 ≠ 0 then s.setPC (s.pc + 12) else s.advancePC := by
  by_cases h : get s 9 = 0
  · rw [ite_eq_right (fun no => no h)]
    change s.readReg64 (r 9) = 0 at h
    simp [Program.evalInst,execInstWithSvc,dispatch,State.readReg,h]
  · rw [ite_eq_left h]
    change s.readReg64 (r 9) ≠ 0#64 at h
    simp [Program.evalInst,execInstWithSvc,dispatch,State.readReg,h]


def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.state+48) :: quiet e 1 :: quiet e 2 :: quiet e 3 :: quiet e 4 ::
    (if reset m a then clearLog e m a else lastLog e a)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  let s1 := (put s0 9 (addr (slot m a))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 9 0 48 (a.state+48)
    (by decide) (by decide) rfl (by rw [H0.right,← BitVec.ofNat_add])
    (fun _ hj => addr_within_sub he.stateFit (EpochReset.layout he kind).1 hj)
  let s2 := (put s1 9 (addr (slot m a) >>> log2SlotsPerEpoch a.preset)).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 9 (addr (slot m a) >>> log2SlotsPerEpoch a.preset)
    (by decide) (by decide) (lsr 9 9 (log2SlotsPerEpoch a.preset)) rfl (by
      rw [lsrStep _ _ _ _ _ (by cases a.preset <;> decide)]
      change (put s1 9 (get s1 9 >>> _)).advancePC = _
      simp only [s1,getNext,getPutSame _ 9 _ (by decide)])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 9 ((addr (slot m a) >>> log2SlotsPerEpoch a.preset) + 1)).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 9 ((addr (slot m a) >>> log2SlotsPerEpoch a.preset) + 1)
    (by decide) (by decide) (immOp .ADD 9 9 1) rfl (by
      rw [incStep]
      simp only [s2,getNext,getPutSame _ 9 _ (by decide)])
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  let s4 := (put s3 9 (addr (ref m a))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 9 (addr (ref m a))
    (by decide) (by decide) (bits a.preset) rfl (by
      rw [maskStep]
      simp only [s3,getNext,getPutSame _ 9 _ (by decide),EpochReset.mask,ref])
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  have idx : get s4 9 = addr (ref m a) := by simp only [s4,getNext,getPutSame _ 9 _ (by decide)]
  rw [footprint]

  have loaded : e.prog.CodeLoaded s4.mem := H4.mem.symm ▸ ha.2.loaded
  have eq : get s4 9 = 0 ↔ reset m a := by
    rw [idx]
    have bound := EpochReset.validIndex kind m a
    have small : (EpochReset.period kind a.preset).toNat < 2^64 := by cases a.preset <;> decide
    simp only [reset,EpochReset.reset,kind,reduceCtorEq,false_or,ref]
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans bound small)]
    rfl
  by_cases yes : reset m a
  · rw [ite_eq_left yes]
    have step4 : Fragment e s4 s4.advancePC (quiet e 4) :=
      one (s := s4) (i := ⟨4,by decide⟩) ha.1 loaded H4.running H4.pc rfl rfl
        ((branch e.prog s4).trans (ite_eq_right (fun no => no (eq.mpr yes))))
        (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
    obtain ⟨f,hw,post⟩ := clear he ha s4.advancePC H4.follow yes H4.follow.right
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (hw))))),post⟩
  · rw [ite_eq_right yes]
    let b := s4.setPC (s4.pc+12)
    have step4 : Fragment e s4 b (quiet e 4) :=
      one (s := s4) (i := ⟨4,by decide⟩) ha.1 loaded H4.running H4.pc rfl rfl
        ((branch e.prog s4).trans (ite_eq_left (mt eq.mp yes)))
        (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
    have H7 : Ready e a 7 b := H4.jump 12 (by decide)
    have perm (q) (h : Writable m a q) : b.mem.canWrite q 1 = true := by
      rw [H7.mem];exact (ha.2.writePerm q h).2
    have mem : b.mem.read8 = m := by rw [H7.mem];exact funext ha.2.memory
    obtain ⟨f,hw,post⟩ := finish he ha b H7.pc H7.running H7.sp H7.fp H7.saved H7.out
      loaded perm ⟨fun h => (yes h).elim,fun _ => mem⟩
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (hw))))),post⟩
private structure Safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true,addr a.out,8⟩ ∨ x = ⟨false,addr (a.state+48),8⟩ ∨
      (reset m a ∧ x = ⟨true,addr (dest m a),8⟩)
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e m a (footprint e m a) (stepBound m a) := by
  unfold footprint
  split
  · rename_i yes
    refine ⟨?_,rfl,?_,by simp [clearLog,lastLog,stepBound]⟩
    · simp [clearLog,lastLog,readLog,writeLog,quiet]
    · simp [clearLog,lastLog,readLog,writeLog,quiet,yes]
  · refine ⟨?_,rfl,?_,by simp [clearLog,lastLog,stepBound]⟩
    · simp [lastLog,readLog,writeLog,quiet]
    · simp [lastLog,readLog,writeLog,quiet]

private theorem oneWord {p j : Nat} (hf : Fits p 8) (lt : j < 8) :
    Within p 8 (addr p + addr j) :=
  addr_within_sub hf (by decide : 0+8 ≤ 8) lt

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e m a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | rfl | ⟨yes,rfl⟩
  · exact Or.inl (addr_within_sub he.outFits (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  · exact addr_within_sub he.stateFit (EpochReset.layout he kind).1 (List.mem_range.mp hj)
  · exact Or.inr ⟨yes,oneWord (p := dest m a) (EpochReset.fits he kind) (List.mem_range.mp hj)⟩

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
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have same := EpochReset.same (k := kind) hm he
  simp only [footprint,clearLog,lastLog,readLog,writeLog,quiet,pcAt,dest,reset,EpochReset.destination,
    EpochReset.delta,EpochReset.reset,same,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.ProcessEth1DataReset.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 0x1be8, 4096, 4096⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 40 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.config)).write 2 (addr sampleArgs.scratch)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 40
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 40 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 40),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 40 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 40 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 40))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

private theorem writableAbove (q : Lantern.Reference.Address)
    (h : Writable sampleMem.read8 sampleArgs q) : 0x2000038 ≤ q.toNat := by
  rcases h with h|⟨_,h⟩
  · exact Nat.le_trans (by decide : 0x2000038 ≤ 0x2100000) h.1
  · exact Nat.le_trans (Nat.le_add_right _ _) h.1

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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      have := writableAbove q hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 40 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x1be8 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      have := writableAbove q hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.ProcessEth1DataReset
