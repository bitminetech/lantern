import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeStateCheckpoints
import LanternModels.ARM64.lantern_node_state_checkpointsImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeStateCheckpoints

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeStateCheckpoints
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev contract := spec
abbrev stepBound (_m : Lantern.Reference.Memory) (_a : Args) := 33

def words (p : Preset) := match p with
  | .mainnet => lantern_node_state_checkpoints.words0
  | .minimal => lantern_node_state_checkpoints.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev high (p : Preset) : BitVec 12 := BitVec.ofNat 12 (offset p / 4096)
private abbrev addBase (p : Preset) : Instr := .addSubImm .W64 .ADD (r 10) (r 0) (high p) true
private abbrev low (p : Preset) (i : Nat) := addr (offset p % 4096 + i)
private abbrev copyIn (p : Preset) (i : Nat) := field 9 10 (low p i)
private abbrev copyOut (i : Nat) := publish (r 9) 1 (addr i)

def instrs (p : Preset) : Array Instr :=
  #[addBase p,
    copyIn p 0,copyOut 0, copyIn p 8,copyOut 8, copyIn p 16,copyOut 16, copyIn p 24,copyOut 24, copyIn p 32,copyOut 32, copyIn p 40,copyOut 40, copyIn p 48,copyOut 48, copyIn p 56,copyOut 56, copyIn p 64,copyOut 64, copyIn p 72,copyOut 72, copyIn p 80,copyOut 80, copyIn p 88,copyOut 88, copyIn p 96,copyOut 96, copyIn p 104,copyOut 104, copyIn p 112,copyOut 112,
    movZ 0 0,retInst]

theorem decoded (p : Preset) (i : Fin 33) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 132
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 33} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 132 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 132 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 33}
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


private theorem pageStep (p : Program) (s : State) (pr : Preset) :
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
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < 33) (pc : b.pc = pcAt e k)
    (op : (instrs a.preset)[k]! = publish src base (addr off)) (ptr : get b base + addr off = addr p)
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
  · apply one (i := ⟨k,small⟩) ha.1 loaded run pc
    all_goals simp only [op]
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
  base : get s 10 = addr a.state + addr (offset a.preset / 4096 * 4096)
  out : get s 1 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  read : ∀ q, Within a.state a.stateBytes q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true


private theorem pair {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (ha : admitted e m a) {s : State} {i pc : Nat} (h : Ready e m a i pc s)
    (le : i+8 ≤ 120) (al : i % 8 = 0) (bound : pc+1 < 33)
    (op : (instrs a.preset)[pc]! = copyIn a.preset i)
    (op' : (instrs a.preset)[pc+1]! = copyOut i) :
    ∃ b, Ready e m a (i+8) (pc+2) b ∧ ∀ l, Runs e m a b l →
      Runs e m a s (readLog e pc (src a+i) :: writeLog e (pc+1) (a.out+i) :: l) := by
  have loc : get s 10 + low a.preset i = addr (src a+i) := by
    simp only [h.base,low,src,← BitVec.ofNat_add]
    apply congrArg addr
    omega
  have access : s.mem.canRead (get s 10 + low a.preset i) 8 = true := by
    rw [loc]
    have hf : Fits (src a) 120 := by
      have := he.stateFit
      have := layout he
      unfold Fits src at *
      omega
    exact canRead8_of_canRead1 _ _ (fun _ hj =>
      h.read _ (sourceWithin he (addr_within_sub hf le hj)))
  have word : s.mem.read64 (addr (src a+i)) = addr (u64At m (src a+i)) := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),equalWord he h.copied le,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (GetCurrentEpoch.u64At_lt _ _)]
  let val := addr (u64At m (src a+i))
  let t := (put s 9 val).advancePC
  have load : Fragment e s t (readLog e pc (src a+i)) := by
    apply one (i := ⟨pc,by omega⟩) ha.1 h.code h.running h.pcEq
    all_goals simp only [op,copyIn]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ access,loc,word]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pcEq,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  have ptr : get t 1 + addr i = addr (a.out+i) := by
    simp (config := {decide := true}) only [t,getNext,getPutOther,h.out,← BitVec.ofNat_add]
  have vt : get t 9 = val := by simp (config := {decide := true}) only [t,getNext,getPutSame]
  have pc1 : t.pc = pcAt e (pc+1) := advancePcAt (s := put s 9 _) h.pcEq
  obtain ⟨store,code,w⟩ := emit ha (b := t) h.code h.running h.sp (pc+1) (r 9) 1 i
    (a.out+i) (u64At m (src a+i)) bound pc1 op' ptr vt (GetCurrentEpoch.u64At_lt _ _)
    (wordBounds he le al).2.2.1 h.write (allow le)
  let b := (t.setMem (t.mem.write64 (addr (a.out+i)) val)).advancePC
  have base : get t 10 = get s 10 := by simp (config := {decide := true}) only [t,getNext,getPutOther]
  have out : get t 1 = get s 1 := by simp (config := {decide := true}) only [t,getNext,getPutOther]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get t k = get e.state k := by
    simp only [t,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18))]
    exact h.saved k lo up
  refine ⟨b,⟨code,h.running,advancePcAt (s := t.setMem _) pc1,extend he h.copied le w,h.sp,h.fp,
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
    (ha : admitted e m a) {c : State} (h : Ready e m a 120 31 c) :
    Runs e m a c [quiet e 31,quiet e 32] := by
  have pc := h.pcEq
  have loaded2 := h.code
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 32 := advancePcAt (s := put c 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨32,by decide⟩) ha.1 loaded2 pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 32 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 31) :=
    one (s := c) (i := ⟨31,by decide⟩) ha.1 loaded2 h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact after h.copied

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 ::
    readLog e 1 (src a + 0) ::
    writeLog e 2 (a.out + 0) ::
    readLog e 3 (src a + 8) ::
    writeLog e 4 (a.out + 8) ::
    readLog e 5 (src a + 16) ::
    writeLog e 6 (a.out + 16) ::
    readLog e 7 (src a + 24) ::
    writeLog e 8 (a.out + 24) ::
    readLog e 9 (src a + 32) ::
    writeLog e 10 (a.out + 32) ::
    readLog e 11 (src a + 40) ::
    writeLog e 12 (a.out + 40) ::
    readLog e 13 (src a + 48) ::
    writeLog e 14 (a.out + 48) ::
    readLog e 15 (src a + 56) ::
    writeLog e 16 (a.out + 56) ::
    readLog e 17 (src a + 64) ::
    writeLog e 18 (a.out + 64) ::
    readLog e 19 (src a + 72) ::
    writeLog e 20 (a.out + 72) ::
    readLog e 21 (src a + 80) ::
    writeLog e 22 (a.out + 80) ::
    readLog e 23 (src a + 88) ::
    writeLog e 24 (a.out + 88) ::
    readLog e 25 (src a + 96) ::
    writeLog e 26 (a.out + 96) ::
    readLog e 27 (src a + 104) ::
    writeLog e 28 (a.out + 104) ::
    readLog e 29 (src a + 112) ::
    writeLog e 30 (a.out + 112) ::
    [quiet e 31,quiet e 32]

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have base : get s0 0 = addr a.state := ha.2.argRegs 0 (by simp [argsList])
  have out : get s0 1 = addr a.out := ha.2.argRegs 1 (by simp [argsList])
  let s1 := (put s0 10 (get s0 0 + addr (offset a.preset / 4096 * 4096))).advancePC
  have first : Fragment e s0 s1 (quiet e 0) :=
    one (s := s0) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      (pageStep _ _ a.preset) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  have H0 : Ready e m a 0 1 s1 := by
    refine ⟨ha.2.loaded,ha.2.running,advancePcAt (s := put s0 10 _) pc,?_,rfl,rfl,?_,?_,?_,
      ha.2.readPerm,fun q h => (ha.2.writePerm q h).2⟩
    · change Copied m a e.state.mem.read8 0
      rw [show e.state.mem.read8 = m from funext ha.2.memory]
      exact start m a
    · simp (config := {decide := true}) only [s1,getNext,getPutSame,base]
    · simp (config := {decide := true}) only [s1,getNext,getPutOther,out]
    · intro k lo up
      simp only [s1,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
      rfl
  obtain ⟨b0,H1,pair0⟩ := pair he ha H0 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b1,H2,pair1⟩ := pair he ha H1 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b2,H3,pair2⟩ := pair he ha H2 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b3,H4,pair3⟩ := pair he ha H3 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b4,H5,pair4⟩ := pair he ha H4 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b5,H6,pair5⟩ := pair he ha H5 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b6,H7,pair6⟩ := pair he ha H6 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b7,H8,pair7⟩ := pair he ha H7 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b8,H9,pair8⟩ := pair he ha H8 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b9,H10,pair9⟩ := pair he ha H9 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b10,H11,pair10⟩ := pair he ha H10 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b11,H12,pair11⟩ := pair he ha H11 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b12,H13,pair12⟩ := pair he ha H12 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b13,H14,pair13⟩ := pair he ha H13 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨b14,H15,pair14⟩ := pair he ha H14 (by decide) (by decide) (by decide) rfl rfl
  obtain ⟨f,walk,post⟩ := pair0 _ (pair1 _ (pair2 _ (pair3 _ (pair4 _ (pair5 _ (pair6 _ (pair7 _ (pair8 _ (pair9 _ (pair10 _ (pair11 _ (pair12 _ (pair13 _ (pair14 _ (finish ha H15)))))))))))))))
  exact ⟨f,first _ _ walk,post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨false,addr (src a+0),8⟩ ∨
    x = ⟨true,addr (a.out+0),8⟩ ∨
    x = ⟨false,addr (src a+8),8⟩ ∨
    x = ⟨true,addr (a.out+8),8⟩ ∨
    x = ⟨false,addr (src a+16),8⟩ ∨
    x = ⟨true,addr (a.out+16),8⟩ ∨
    x = ⟨false,addr (src a+24),8⟩ ∨
    x = ⟨true,addr (a.out+24),8⟩ ∨
    x = ⟨false,addr (src a+32),8⟩ ∨
    x = ⟨true,addr (a.out+32),8⟩ ∨
    x = ⟨false,addr (src a+40),8⟩ ∨
    x = ⟨true,addr (a.out+40),8⟩ ∨
    x = ⟨false,addr (src a+48),8⟩ ∨
    x = ⟨true,addr (a.out+48),8⟩ ∨
    x = ⟨false,addr (src a+56),8⟩ ∨
    x = ⟨true,addr (a.out+56),8⟩ ∨
    x = ⟨false,addr (src a+64),8⟩ ∨
    x = ⟨true,addr (a.out+64),8⟩ ∨
    x = ⟨false,addr (src a+72),8⟩ ∨
    x = ⟨true,addr (a.out+72),8⟩ ∨
    x = ⟨false,addr (src a+80),8⟩ ∨
    x = ⟨true,addr (a.out+80),8⟩ ∨
    x = ⟨false,addr (src a+88),8⟩ ∨
    x = ⟨true,addr (a.out+88),8⟩ ∨
    x = ⟨false,addr (src a+96),8⟩ ∨
    x = ⟨true,addr (a.out+96),8⟩ ∨
    x = ⟨false,addr (src a+104),8⟩ ∨
    x = ⟨true,addr (a.out+104),8⟩ ∨
    x = ⟨false,addr (src a+112),8⟩ ∨
    x = ⟨true,addr (a.out+112),8⟩
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  refine ⟨?_,rfl,?_,by simp [footprint,stepBound]⟩
  · simp [footprint,readLog,writeLog,quiet]
  · simp [footprint,readLog,writeLog,quiet]

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have hf : Fits (src a) 120 := by
    have := he.stateFit
    have := layout he
    unfold Fits src at *
    omega
  rcases hs.accesses _ hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sourceWithin he (addr_within_sub hf (by decide : 0+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 0+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 8+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 8+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 16+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 16+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 24+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 24+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 32+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 32+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 40+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 40+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 48+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 48+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 56+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 56+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 64+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 64+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 72+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 72+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 80+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 80+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 88+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 88+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 96+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 96+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 104+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 104+8 ≤ 120) (List.mem_range.mp hj)
  · exact sourceWithin he (addr_within_sub hf (by decide : 112+8 ≤ 120) (List.mem_range.mp hj))
  · exact addr_within_sub he.outFits (by decide : 112+8 ≤ 120) (List.mem_range.mp hj)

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
  simp only [footprint,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeStateCheckpoints.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, 0x2000038, 0x2100000, 0x1be8⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (_p : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 132 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.state)).write 1 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 132
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 132 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 132),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 132 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 132 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 132))]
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 120 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 132 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0x1be8 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 120 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.NodeStateCheckpoints
