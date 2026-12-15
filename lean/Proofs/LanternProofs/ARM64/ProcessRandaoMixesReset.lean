import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.ProcessRandaoMixesReset
import LanternModels.ARM64.lantern_process_randao_mixes_resetImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.ProcessRandaoMixesReset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProcessRandaoMixesReset
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


open Lantern.Reference.EpochReset (Write slot)
open Lantern.Reference.ComputeEpochAtSlot (log2SlotsPerEpoch)

open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 19

def words (p : Preset) := match p with
  | .mainnet => lantern_process_randao_mixes_reset.words0
  | .minimal => lantern_process_randao_mixes_reset.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (p : Preset) : BitVec 12 := BitVec.ofNat 12 (offset p / 4096)
private abbrev addBase (p : Preset) : Instr := .addSubImm .W64 .ADD (r 11) (r 0) (high p) true
private abbrev bits (d : Nat) (p : Preset) : Instr :=
  .logicalImm .W64 .AND (r d) (r d) (addr ((period p).toNat - 1))
private abbrev plus (d : Nat) : Instr := .addSubShift .W64 .ADD (r d) (r 11) (r d) .LSL 5

def instrs (p : Preset) : Array Instr :=
  #[field 9 0 48,lsr 9 9 (log2SlotsPerEpoch p),immOp .ADD 10 9 1,bits 9 p,bits 10 p,
    addBase p,plus 9,plus 10,field 12 9 328,field 13 9 336,field 14 9 344,field 15 9 352,
    publish (r 12) 10 328,publish (r 13) 10 336,publish (r 14) 10 344,publish (r 15) 10 352,
    publish .xzr 3 0,movZ 0 0,retInst]

theorem decoded (p : Preset) (i : Fin 19) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 76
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 19} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 76 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 76 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 19}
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
    (hi : i < 19) (op : (instrs a.preset)[i]! = field dst base (addr off))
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
    (hi : i < 19) (op : Instr) (hw : (instrs a.preset)[i]! = op)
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
      (put s 11 (get s 0 + addr (offset pr / 4096 * 4096))).advancePC := by
  cases pr <;> simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res] <;> rfl

private theorem incStep (p : Program) (s : State) : p.evalInst (immOp .ADD 10 9 1) s =
    (put s 10 (get s 9 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem maskStep (d : Nat) (p : Program) (s : State) (pr : Preset) : p.evalInst (bits d pr) s =
    (put s d (get s d &&& addr ((period pr).toNat-1))).advancePC := by
  rfl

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
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < 19) (pc : b.pc = pcAt e k)
    (op : (instrs a.preset)[k]! = publish src base (addr off)) (ptr : get b base + addr off = addr p)
    (value : b.readReg64 src = addr n) (bound : n < 2^64) (hf : Fits p 8)
    (perm : ∀ q, Writable m a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable m a q) :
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
  · apply one (i := ⟨k,small⟩) ha.1 loaded run pc
    all_goals simp only [op]
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · exact ⟨bound,(readLE_write64 b.mem p (addr n) hf).trans (Nat.mod_eq_of_lt bound)⟩
  · exact read8_write64_outside _ _ hf _



private theorem baseAddr (m : Lantern.Reference.Memory) (a : Args) (b : Bool) (d : Nat) :
    (addr a.state + addr (offset a.preset / 4096 * 4096) + (addr (index m a b) <<< 5))
      + addr (328+d) = addr (mix m a b + d) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,show BitVec.twoPow 64 5 = addr 32 from rfl,← BitVec.ofNat_mul,
    Nat.mul_comm (index m a b) 32]
  have low : offset a.preset % 4096 = 328 := by cases a.preset <;> rfl
  simp only [← BitVec.ofNat_add,mix,delta]
  apply congrArg addr
  omega


def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.state+48) ::
    quiet e 1 ::
    quiet e 2 ::
    quiet e 3 ::
    quiet e 4 ::
    quiet e 5 ::
    quiet e 6 ::
    quiet e 7 ::
    readLog e 8 (mix m a false + 0) ::
    readLog e 9 (mix m a false + 8) ::
    readLog e 10 (mix m a false + 16) ::
    readLog e 11 (mix m a false + 24) ::
    writeLog e 12 (mix m a true + 0) ::
    writeLog e 13 (mix m a true + 8) ::
    writeLog e 14 (mix m a true + 16) ::
    writeLog e 15 (mix m a true + 24) ::
    [writeLog e 16 a.out,quiet e 17,quiet e 18]


private theorem subWithin {p off : Nat} (le : off+8 ≤ 32) {q : Lantern.Reference.Address}
    (h : Within (p+off) 8 q) : Within p 32 q := by
  unfold Within at *
  omega

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s16 : State) (pc16 : s16.pc = pcAt e 16)
    (loaded16 : e.prog.CodeLoaded s16.mem) (run : s16.status = .Running) (sp : s16.sp = e.state.sp)
    (out : get s16 3 = addr a.out)
    (regs : ∀ k, 18 ≤ k → k ≤ 30 → get s16 k = get e.state k)
    (fp : floatingState s16 = floatingState e.state)
    (perm16 : ∀ q, Writable m a q → s16.mem.canWrite q 1 = true)
    (post : ∀ g, Write s16.mem.read8 a.out 0 g → Post m a 0 g) :
    Runs e m a s16 [writeLog e 16 a.out,quiet e 17,quiet e 18] := by
  obtain ⟨st2,loaded2,z⟩ := emit ha (b := s16) loaded16 run sp 16 .xzr 3 0 a.out 0
    (by decide) pc16 rfl ((BitVec.add_zero _).trans out) rfl (by decide) he.outFits perm16 (fun _ h => Or.inl h)
  let c := (s16.setMem (s16.mem.write64 (addr a.out) (addr 0))).advancePC
  have pc : c.pc = pcAt e 17 := advancePcAt (s := s16.setMem _) pc16
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 18 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get s16 k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact regs k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨18,by decide⟩) ha.1 loaded2 pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) run
    fetched (by rfl) (by rw [last]; exact run)
  have obs : e.mkEvent retInst d = quiet e 18 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 17) :=
    one (s := c) (i := ⟨17,by decide⟩) ha.1 loaded2 run pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩)
  refine ⟨f,st2 _ _ (third _ _ done),⟨⟨rfl,sp,?_,?_⟩,fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact post _ z

private theorem storeAll {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s12 : State) (H12 : Ready e a 12 s12)
    (dest : ∀ i, get s12 10 + addr (328+i) = addr (mix m a true + i))
    (value0 : get s12 12 = addr (mixWord m a 0))
    (value1 : get s12 13 = addr (mixWord m a 8))
    (value2 : get s12 14 = addr (mixWord m a 16))
    (value3 : get s12 15 = addr (mixWord m a 24))
    : Runs e m a s12 [writeLog e 12 (mix m a true + 0),writeLog e 13 (mix m a true + 8),
        writeLog e 14 (mix m a true + 16),writeLog e 15 (mix m a true + 24),
        writeLog e 16 a.out,quiet e 17,quiet e 18] := by
  have loaded12 : e.prog.CodeLoaded s12.mem := H12.mem.symm ▸ ha.2.loaded
  have perm12 (q) (w : Writable m a q) : s12.mem.canWrite q 1 = true := by
    rw [H12.mem];exact (ha.2.writePerm q w).2
  obtain ⟨step12,loaded13,w0⟩ := emit ha (b := s12) loaded12 H12.running H12.sp 12 (r 12) 10 328
    (mix m a true + 0) (mixWord m a 0) (by decide) H12.pc rfl (dest 0) value0
    (GetCurrentEpoch.u64At_lt _ _) (wordLayout he true (by decide : 0+8 ≤ 32) (by decide)).1
    perm12 (fun _ h => Or.inr (subWithin (by decide : 0+8 ≤ 32) h))
  let s13 := (s12.setMem (s12.mem.write64 (addr (mix m a true + 0)) (addr (mixWord m a 0)))).advancePC
  have pc13 : s13.pc = pcAt e 13 := advancePcAt (s := s12.setMem _) H12.pc
  have perm13 (q) (allow : Writable m a q) : s13.mem.canWrite q 1 = true := by
    have ok := perm12 q allow
    change (s12.mem.write64 (addr (mix m a true + 0)) (addr (mixWord m a 0))).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using ok
  obtain ⟨step13,loaded14,w1⟩ := emit ha (b := s13) loaded13 H12.running H12.sp 13 (r 13) 10 336
    (mix m a true + 8) (mixWord m a 8) (by decide) pc13 rfl (dest 8) value1
    (GetCurrentEpoch.u64At_lt _ _) (wordLayout he true (by decide : 8+8 ≤ 32) (by decide)).1
    perm13 (fun _ h => Or.inr (subWithin (by decide : 8+8 ≤ 32) h))
  let s14 := (s13.setMem (s13.mem.write64 (addr (mix m a true + 8)) (addr (mixWord m a 8)))).advancePC
  have pc14 : s14.pc = pcAt e 14 := advancePcAt (s := s13.setMem _) pc13
  have perm14 (q) (allow : Writable m a q) : s14.mem.canWrite q 1 = true := by
    have ok := perm13 q allow
    change (s13.mem.write64 (addr (mix m a true + 8)) (addr (mixWord m a 8))).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using ok
  obtain ⟨step14,loaded15,w2⟩ := emit ha (b := s14) loaded14 H12.running H12.sp 14 (r 14) 10 344
    (mix m a true + 16) (mixWord m a 16) (by decide) pc14 rfl (dest 16) value2
    (GetCurrentEpoch.u64At_lt _ _) (wordLayout he true (by decide : 16+8 ≤ 32) (by decide)).1
    perm14 (fun _ h => Or.inr (subWithin (by decide : 16+8 ≤ 32) h))
  let s15 := (s14.setMem (s14.mem.write64 (addr (mix m a true + 16)) (addr (mixWord m a 16)))).advancePC
  have pc15 : s15.pc = pcAt e 15 := advancePcAt (s := s14.setMem _) pc14
  have perm15 (q) (allow : Writable m a q) : s15.mem.canWrite q 1 = true := by
    have ok := perm14 q allow
    change (s14.mem.write64 (addr (mix m a true + 16)) (addr (mixWord m a 16))).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using ok
  obtain ⟨step15,loaded16,w3⟩ := emit ha (b := s15) loaded15 H12.running H12.sp 15 (r 15) 10 352
    (mix m a true + 24) (mixWord m a 24) (by decide) pc15 rfl (dest 24) value3
    (GetCurrentEpoch.u64At_lt _ _) (wordLayout he true (by decide : 24+8 ≤ 32) (by decide)).1
    perm15 (fun _ h => Or.inr (subWithin (by decide : 24+8 ≤ 32) h))
  let s16 := (s15.setMem (s15.mem.write64 (addr (mix m a true + 24)) (addr (mixWord m a 24)))).advancePC
  have pc16 : s16.pc = pcAt e 16 := advancePcAt (s := s15.setMem _) pc15
  have perm16 (q) (allow : Writable m a q) : s16.mem.canWrite q 1 = true := by
    have ok := perm15 q allow
    change (s15.mem.write64 (addr (mix m a true + 24)) (addr (mixWord m a 24))).canWrite q 1 = true
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using ok
  have mem : s12.mem.read8 = m := by rw [H12.mem];exact funext ha.2.memory
  rw [mem] at w0
  obtain ⟨f,hw,post⟩ := finish he ha s16 pc16 loaded16 H12.running H12.sp H12.out H12.saved H12.fp perm16
    (fun _ z => after he w0 w1 w2 w3 z)
  exact ⟨f,step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ hw))),post⟩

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
    (fun _ hj => addr_within_sub he.stateFit (layout he false).1 hj)
  let s2 := (put s1 9 (addr (slot m a) >>> log2SlotsPerEpoch a.preset)).advancePC
  obtain ⟨step1,H2⟩ := logicalStep ha (s := s1) H1 9 (addr (slot m a) >>> log2SlotsPerEpoch a.preset)
    (by decide) (by decide) (lsr 9 9 (log2SlotsPerEpoch a.preset)) rfl (by
      rw [lsrStep _ _ _ _ _ (by cases a.preset <;> decide)]
      change (put s1 9 (get s1 9 >>> _)).advancePC = _
      simp only [s1,getNext,getPutSame _ 9 _ (by decide)])
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) rfl rfl
  let s3 := (put s2 10 (shifted m a true)).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 10 (shifted m a true)
    (by decide) (by decide) (immOp .ADD 10 9 1) rfl (by
      rw [incStep]
      simp only [s2,getNext,getPutSame _ 9 _ (by decide)]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  let s4 := (put s3 9 (addr (index m a false))).advancePC
  obtain ⟨step3,H4⟩ := logicalStep ha (s := s3) H3 9 (addr (index m a false))
    (by decide) (by decide) (bits 9 a.preset) rfl (by
      rw [maskStep,← indexMask]
      simp (config := {decide := true}) only [s3, s2,getNext,getPutSame,getPutOther]
      rfl)
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl
  let s5 := (put s4 10 (addr (index m a true))).advancePC
  obtain ⟨step4,H5⟩ := logicalStep ha (s := s4) H4 10 (addr (index m a true))
    (by decide) (by decide) (bits 10 a.preset) rfl (by
      rw [maskStep,← indexMask]
      simp (config := {decide := true}) only [s4, s3,getNext,getPutSame,getPutOther])
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) rfl rfl
  let s6 := (put s5 11 (addr a.state + addr (offset a.preset / 4096 * 4096))).advancePC
  obtain ⟨step5,H6⟩ := logicalStep ha (s := s5) H5 11 (addr a.state + addr (offset a.preset / 4096 * 4096))
    (by decide) (by decide) (addBase a.preset) rfl (by
      rw [pageStep,H5.right])
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) rfl rfl
  let s7 := (put s6 9 (addr a.state + addr (offset a.preset / 4096 * 4096) + (addr (index m a false) <<< 5))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 9 (addr a.state + addr (offset a.preset / 4096 * 4096) + (addr (index m a false) <<< 5))
    (by decide) (by decide) (plus 9) rfl (by
      rw [show plus 9 = Lantern.Proofs.ARM64.lantern_seen_size.add 9 11 9 5 from rfl,
          Lantern.Proofs.ARM64.lantern_seen_size.addStep _ _ _ _ _ _ (by decide)]
      change (put s6 9 (get s6 11 + (get s6 9 <<< 5))).advancePC = _
      simp (config := {decide := true}) only [s6, s5, s4,getNext,getPutSame,getPutOther])
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let s8 := (put s7 10 (addr a.state + addr (offset a.preset / 4096 * 4096) + (addr (index m a true) <<< 5))).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 10 (addr a.state + addr (offset a.preset / 4096 * 4096) + (addr (index m a true) <<< 5))
    (by decide) (by decide) (plus 10) rfl (by
      rw [show plus 10 = Lantern.Proofs.ARM64.lantern_seen_size.add 10 11 10 5 from rfl,
          Lantern.Proofs.ARM64.lantern_seen_size.addStep _ _ _ _ _ _ (by decide)]
      change (put s7 10 (get s7 11 + (get s7 10 <<< 5))).advancePC = _
      simp (config := {decide := true}) only [s7, s6, s5, s4,getNext,getPutSame,getPutOther])
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 12 (addr (mixWord m a 0))).advancePC
  obtain ⟨step8,H9⟩ := readStep ha (s := s8) H8 12 9 328 (mix m a false + 0)
    (by decide) (by decide) rfl (by
      simp (config := {decide := true}) only [s8, s7,getNext,getPutSame,getPutOther]
      exact baseAddr m a false 0)
    (by intro l hl
        have hd := (layout he false).2.1
        unfold mix
        rw [Nat.add_assoc a.state]
        exact addr_within_sub he.stateFit (by omega : delta m a false + 0 + 8 ≤ a.stateBytes) hl)
  let s10 := (put s9 13 (addr (mixWord m a 8))).advancePC
  obtain ⟨step9,H10⟩ := readStep ha (s := s9) H9 13 9 336 (mix m a false + 8)
    (by decide) (by decide) rfl (by
      simp (config := {decide := true}) only [s9, s8, s7,getNext,getPutSame,getPutOther]
      exact baseAddr m a false 8)
    (by intro l hl
        have hd := (layout he false).2.1
        unfold mix
        rw [Nat.add_assoc a.state]
        exact addr_within_sub he.stateFit (by omega : delta m a false + 8 + 8 ≤ a.stateBytes) hl)
  let s11 := (put s10 14 (addr (mixWord m a 16))).advancePC
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 14 9 344 (mix m a false + 16)
    (by decide) (by decide) rfl (by
      simp (config := {decide := true}) only [s10, s9, s8, s7,getNext,getPutSame,getPutOther]
      exact baseAddr m a false 16)
    (by intro l hl
        have hd := (layout he false).2.1
        unfold mix
        rw [Nat.add_assoc a.state]
        exact addr_within_sub he.stateFit (by omega : delta m a false + 16 + 8 ≤ a.stateBytes) hl)
  let s12 := (put s11 15 (addr (mixWord m a 24))).advancePC
  obtain ⟨step11,H12⟩ := readStep ha (s := s11) H11 15 9 352 (mix m a false + 24)
    (by decide) (by decide) rfl (by
      simp (config := {decide := true}) only [s11, s10, s9, s8, s7,getNext,getPutSame,getPutOther]
      exact baseAddr m a false 24)
    (by intro l hl
        have hd := (layout he false).2.1
        unfold mix
        rw [Nat.add_assoc a.state]
        exact addr_within_sub he.stateFit (by omega : delta m a false + 24 + 8 ≤ a.stateBytes) hl)
  have dest (i : Nat) : get s12 10 + addr (328+i) = addr (mix m a true + i) := by
    simp (config := {decide := true}) only [s12, s11, s10, s9, s8,getNext,getPutSame,getPutOther]
    exact baseAddr m a true i
  have value0 : get s12 12 = addr (mixWord m a 0) := by
    simp (config := {decide := true}) only [s12, s11, s10, s9,getNext,getPutSame,getPutOther]
  have value1 : get s12 13 = addr (mixWord m a 8) := by
    simp (config := {decide := true}) only [s12, s11, s10,getNext,getPutSame,getPutOther]
  have value2 : get s12 14 = addr (mixWord m a 16) := by
    simp (config := {decide := true}) only [s12, s11,getNext,getPutSame,getPutOther]
  have value3 : get s12 15 = addr (mixWord m a 24) := by
    simp (config := {decide := true}) only [s12,getNext,getPutSame,getPutOther]
  obtain ⟨f,hw,post⟩ := storeAll he ha s12 H12 dest value0 value1 value2 value3
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (hw)))))))))))),post⟩

private structure Safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨false,addr (a.state+48),8⟩ ∨
    x = ⟨false,addr (mix m a false + 0),8⟩ ∨
    x = ⟨false,addr (mix m a false + 8),8⟩ ∨
    x = ⟨false,addr (mix m a false + 16),8⟩ ∨
    x = ⟨false,addr (mix m a false + 24),8⟩ ∨
    x = ⟨true,addr (mix m a true + 0),8⟩ ∨
    x = ⟨true,addr (mix m a true + 8),8⟩ ∨
    x = ⟨true,addr (mix m a true + 16),8⟩ ∨
    x = ⟨true,addr (mix m a true + 24),8⟩ ∨
    x = ⟨true,addr a.out,8⟩
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e m a (footprint e m a) (stepBound m a) := by
  refine ⟨?_,rfl,?_,by simp [footprint,stepBound]⟩
  · simp [footprint,readLog,writeLog,quiet]
  · simp [footprint,readLog,writeLog,quiet]

private theorem readWithin {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {i j : Nat} (h : i+8 ≤ 32) (lt : j < 8) :
    Within a.state a.stateBytes (addr (mix m a false+i) + addr j) := by
  have hd := (layout he false).2.1
  unfold mix
  rw [Nat.add_assoc a.state]
  exact addr_within_sub he.stateFit (by omega : delta m a false + i + 8 ≤ a.stateBytes) lt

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
  rcases hs.accesses _ hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact addr_within_sub he.stateFit (layout he false).1 (List.mem_range.mp hj)
  · exact readWithin he (i := 0) (by decide) (List.mem_range.mp hj)
  · exact readWithin he (i := 8) (by decide) (List.mem_range.mp hj)
  · exact readWithin he (i := 16) (by decide) (List.mem_range.mp hj)
  · exact readWithin he (i := 24) (by decide) (List.mem_range.mp hj)
  · exact Or.inr (addr_within_sub (fits he true) (by decide : 0+8 ≤ 32) (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub (fits he true) (by decide : 8+8 ≤ 32) (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub (fits he true) (by decide : 16+8 ≤ 32) (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub (fits he true) (by decide : 24+8 ≤ 32) (List.mem_range.mp hj))
  · exact Or.inl (addr_within_sub he.outFits (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))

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
  have eq := same hm he
  simp only [footprint,readLog,writeLog,quiet,pcAt,eq,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.ProcessRandaoMixesReset.ControlTrace machine controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 76 then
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
  textBytes := 76
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 76 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 76),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 76 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 76 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 76))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

private theorem writableAbove (q : Lantern.Reference.Address)
    (h : Writable sampleMem.read8 sampleArgs q) : 0x2000038 ≤ q.toNat := by
  rcases h with h|h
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 76 at h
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

end Lantern.ARM64.ProcessRandaoMixesReset
