import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternReference.ProduceInSlashing
import LanternModels.ARM64.lantern_produce_in_slashingImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.ProduceInSlashing

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceInSlashing
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 8*(a.first+a.second)+38

abbrev words := lantern_produce_in_slashing.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev shortField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W32 .W32 false (r dst) (.Offset (r base) off)
private abbrev indexed : Instr := .ldr .W64 .X64 false (r 14) (.RegOffset (r 1) (r 15) .UXTX 0)
private abbrev copyReg (dst src : Nat) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
private abbrev cmp8 : Instr := .addSubImm .W64 .SUBS .xzr (r 9) 8 false
private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)

def instrs : Array Instr :=
  #[field 0 0 0,field 9 1 8,immOp .ADD 1 1 16,cmp8,.bCond .CC 104,
    shortField 10 1 0,shortField 11 1 4,copyReg 12 10,copyReg 13 11,movZ 7 0,
    regOp .SUBS .xzr (r 12) (r 13),.bCond .CS 76,regOp .ADD (r 14) (r 1) (r 12),
    shortField 15 14 0,regOp .ADD (r 15) (r 12) (r 15),
    immOp .ADD 14 15 8,regOp .SUBS .xzr (r 14) (r 13),.bCond .HI 52,indexed,
    regOp .SUBS .xzr (r 14) (r 0),.bCond .EQ 12,immOp .ADD 15 15 8,.b (-28),
    .cbz .W64 true (r 7) 20,movZ 7 1,copyReg 12 11,copyReg 13 9,.b (-68),
    movZ 9 1,.b 8,movZ 9 0,publish,movZ 0 0,retInst]

theorem decoded (i : Fin 34) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 136
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} (h : Image e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 34} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl



private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 9))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 136 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 136 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 34}
    (hi : Image e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs)[i.val]! = false)
    (noCall : isCall (instrs)[i.val]! = false)
    (step : e.prog.evalInst (instrs)[i.val]! s = t)
    (observed : event (instrs)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk


private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 31,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 32, quiet e 33]

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    f.mem = e.state.mem.write64 (addr a.out) (addr n) ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 9 9 1) s = (put s 9 (get s 9 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 31 b)
    (n : Nat) (bound : n < 2^64) (index : get b 9 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 32 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 33 := advancePcAt (s := put c 0 0) pc
  have out := h.out
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 2) 8 = true := by
      rw [out,show b.mem = e.state.mem from h.mem]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _
        (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    rw [storeStep _ _ perm,out,show b.mem = e.state.mem from h.mem,
      index]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨33,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 33 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 31,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨31,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 32) :=
    one (s := c) (i := ⟨32,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,rfl,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  · have value : val.toNat = n := Nat.mod_eq_of_lt bound
    rw [← value]
    exact ⟨val.isLt,readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro q hq
    change (e.state.mem.write64 (addr a.out) val).read8 q = _
    rw [read8_write64_outside _ _ he.outFits _ _ hq,ha.2.memory]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩


private theorem canRead4_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem read32_toNat_eq_u32At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read32 (addr a)).toNat = u32At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read32, u32At, readLE]
  rw [bv8_append_toNat,bv8_append_toNat,bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3]
  omega


private theorem loadShort (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 4 = true) :
    p.evalInst (shortField dst base off) s =
      (put s dst ((s.mem.read32 (get s base + off)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 4 = true at hc
  simp [Program.evalInst,execInstWithSvc,shortField,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg,put,
    BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  <;> rfl

def shortLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,4⟩],none⟩

private theorem Ready.next {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 2) :
    Ready e a (i+1) (put s dst v).advancePC := by
  refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
  · have ne : 2#5 ≠ BitVec.ofNat 5 dst := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne,h.out]
  · intro j lo up
    rw [getNext,getPutOther _ _ _ _ (apartReg lo up small.1),h.saved j lo up]

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 2)
    (hi : i < 34) (op : instrs[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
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
  · exact h.next _ _ small

private theorem shortStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 2)
    (hi : i < 34) (op : instrs[i]! = shortField dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 4 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u32At m p))).advancePC
    Fragment e s b (shortLog e i p) ∧ Ready e a (i+1) b := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 4 = true := by
    rw [loc,h.mem]
    exact canRead4_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadShort _ _ _ _ _ perm,loc,h.mem]
      congr 2
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,read32_toNat_eq_u32At _ m ha.2.memory,BitVec.toNat_ofNat]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc,rfl⟩
  · exact h.next _ _ small

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 2)
    (hi : i < 34) (op : Instr) (hw : instrs[i]! = op)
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
  · exact h.next _ _ small

private theorem indexedStep (p : Program) (s : State)
    (hr : s.mem.canRead (get s 1 + (get s 15 <<< (0 : Nat))) 8 = true) :
    p.evalInst indexed s =
      (put s 14 (s.mem.read64 (get s 1 + (get s 15 <<< (0 : Nat))))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 1#5) + (s.readReg64 (.gpr 15#5) <<< (0 : Nat))) 8 = true at hr
  simp only [BitVec.shiftLeft_zero] at hr
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, extendVal,hr,BitVec.shiftLeft_zero]
  <;> rfl

private theorem indexedAccess (s : State) :
    dataAccesses indexed s = [⟨false,get s 1 + (get s 15 <<< (0 : Nat)),8⟩] := by rfl

private theorem decideEQ (p : Program) (s : State) (x y off : BitVec 64)
    (hp : s.pstate = (AddWithCarry64 x (~~~y) true).2) :
    p.evalInst (.bCond .EQ off) s = if x = y then s.setPC (s.pc+off) else s.advancePC := by
  change (if ConditionHolds .EQ s.pstate then s.setPC (s.pc+off) else s.advancePC) = _
  simp only [hp,condEQ,decide_eq_true_eq]

private theorem decideCS (p : Program) (s : State) (x y off : BitVec 64)
    (hp : s.pstate = (AddWithCarry64 x (~~~y) true).2) :
    p.evalInst (.bCond .CS off) s = if y.toNat ≤ x.toNat then s.setPC (s.pc+off) else s.advancePC := by
  change (if s.pstate.c then s.setPC (s.pc+off) else s.advancePC) = _
  simp only [hp,subC,decide_eq_true_eq]

private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (p : PState) : Ready e a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩


def missLog (e : Env) (a : Args) : List Event :=
  quiet e 30 :: finishLog e a

def hitLog (e : Env) (a : Args) : List Event :=
  quiet e 23 :: quiet e 28 :: quiet e 29 :: finishLog e a

def walkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (tail : List Event) : Nat → Nat → List Event
  | _, 0 => quiet e 15 :: quiet e 16 :: quiet e 17 ::
    missLog e a
  | d, n+1 => quiet e 15 :: quiet e 16 :: quiet e 17 ::
    readLog e 18 (base a+d) :: quiet e 19 :: quiet e 20 ::
    (if value m a d = needle m a then tail else
      quiet e 21 :: quiet e 22 :: walkLog e m a tail (d+8) n)

def beginLog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (tail : List Event) (start n : Nat) : List Event :=
  quiet e 10 :: quiet e 11 :: quiet e 12 ::
    shortLog e 13 (base a+start) :: quiet e 14 :: walkLog e m a tail (start+228) n

def secondLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  quiet e 23 :: quiet e 24 :: quiet e 25 :: quiet e 26 ::
    quiet e 27 :: beginLog e m a (hitLog e a) (mid a) a.second

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  readLog e 0 (a.index) :: readLog e 1 (a.record+8) :: quiet e 2 ::
    quiet e 3 :: quiet e 4 :: shortLog e 5 (base a) ::
    shortLog e 6 (base a+4) :: quiet e 7 :: quiet e 8 ::
    quiet e 9 :: beginLog e m a (secondLog e m a) 8 a.first


private theorem natWord (m : Lantern.Reference.Memory) (p : Nat) :
    (addr (u64At m p)).toNat = u64At m p := Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)

private theorem equalWord (m : Lantern.Reference.Memory) (a : Args) (d : Nat) :
    addr (value m a d) = addr (needle m a) ↔ value m a d = needle m a := by
  rw [← BitVec.toNat_inj,value,needle,natWord,natWord]

private def Found (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : List Event) : Prop :=
  ∀ s, Ready e a 23 s →
    get s 0 = addr (needle m a) →
    get s 1 = addr (base a) →
    get s 7 = addr (flag) →
    get s 9 = addr (total a) →
    get s 11 = addr (mid a) →
    Runs e m a s (ref m a) (tail)

private def Loop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : List Event) (d n : Nat) : Prop :=
  ∀ s, Ready e a 15 s →
    get s 0 = addr (needle m a) →
    get s 1 = addr (base a) →
    get s 7 = addr (flag) →
    get s 9 = addr (total a) →
    get s 11 = addr (mid a) →
    get s 15 = addr (d) →
    get s 13 = addr (d+8*n) →
    Runs e m a s (ref m a) (walkLog e m a tail d n)

private def Begin (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (flag : Nat) (tail : List Event) (start n : Nat) : Prop :=
  ∀ s, Ready e a 10 s →
    get s 0 = addr (needle m a) →
    get s 1 = addr (base a) →
    get s 7 = addr (flag) →
    get s 9 = addr (total a) →
    get s 11 = addr (mid a) →
    get s 12 = addr (start) →
    get s 13 = addr (start+228+8*n) →
    Runs e m a s (ref m a) (beginLog e m a tail start n)

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem condLS (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not,decide_eq_true_eq, beq_iff_eq]
  bv_omega


private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have neg := congrArg Bool.not (condLS x y)
  simp only [ConditionHolds,Bool.not_not] at neg
  rw [ConditionHolds,neg]
  by_cases h : x.toNat ≤ y.toNat
  · simp [h,Nat.not_lt.mpr h]
  · simp [h,Nat.lt_of_not_ge h]

private theorem copyStep (p : Program) (s : State) (dst src : Nat) :
    p.evalInst (copyReg dst src) s = (put s dst (get s src)).advancePC := by
  simp [Program.evalInst,copyReg,execInstWithSvc,shiftVal,shift64,evalLogical,show s.readReg64 .xzr = 0#64 from rfl,State.readReg,State.writeReg]
  <;> rfl

private theorem failSearch {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (eq : ref m a = 0) (s30 : State) (H30 : Ready e a 30 s30) :
    Runs e m a s30 (ref m a) (missLog e a) := by
  let s31 := (put s30 9 (0#64)).advancePC
  obtain ⟨step30,H31⟩ := logicalStep ha (s := s30) H30 9 (0#64)
    (by decide) (by decide) (movZ 9 0) rfl (by
      exact movZStep _ _ 9 0)
    (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := finish he ha _ H31 (ref m a) (bound ..) (by simp (config := {decide := true}) only [s31, getPc, getPS, getNext, getPutSame, getPutOther, eq] <;> rfl)
  exact ⟨f,step30 _ _ (walk),post⟩

private theorem succeed {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (eq : ref m a = 1) :
    Found e m a 1 (hitLog e a) := by
  intro s23 H23 nd buf tag len cut
  have step23 : Fragment e s23 (s23.setPC (s23.pc+20)) (quiet e 23) :=
    one (s := s23) (i := ⟨23,by decide⟩) ha.1 (H23.mem.symm ▸ ha.2.loaded) H23.running H23.pc
      rfl rfl (by change e.prog.evalInst (.cbz .W64 true (r 7) 20) s23 = _;simp [Program.evalInst,execInstWithSvc,State.readReg,show s23.readReg64 (r 7) = _ from tag,addr] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  let s28 := s23.setPC (s23.pc+20)
  have H28 : Ready e a 28 s28 := H23.jump _ (by decide)
  let s29 := (put s28 9 (1#64)).advancePC
  obtain ⟨step28,H29⟩ := logicalStep ha (s := s28) H28 9 (1#64)
    (by decide) (by decide) (movZ 9 1) rfl (by
      exact movZStep _ _ 9 1)
    (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) rfl rfl
  have step29 : Fragment e s29 (s29.setPC (s29.pc+(8))) (quiet e 29) :=
    one (s := s29) (i := ⟨29,by decide⟩) ha.1 (H29.mem.symm ▸ ha.2.loaded) H29.running H29.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  let s30 := s29.setPC (s29.pc+(8))
  have H30 : Ready e a 31 s30 := H29.jump _ (by decide)
  obtain ⟨f,walk,post⟩ := finish he ha _ H30 (ref m a) (bound ..) (by
    simp only [s30,s29,getPc,getNext,getPutSame _ 9 _ (by decide),eq] <;> rfl)
  exact ⟨f,step23 _ _ (step28 _ _ (step29 _ _ walk)),post⟩

private theorem inc15 (p : Program) (s : State) : p.evalInst (immOp .ADD 14 15 8) s =
    (put s 14 (get s 15 + addr 8)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem inc21 (p : Program) (s : State) : p.evalInst (immOp .ADD 15 15 8) s =
    (put s 15 (get s 15 + addr 8)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem inc2 (p : Program) (s : State) : p.evalInst (immOp .ADD 1 1 16) s =
    (put s 1 (get s 1 + addr 16)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (flag : Nat) (tail : List Event) (d n : Nat)
    (fit : d+8*n ≤ total a) (aligned : d % 4 = 0)
    (yes : scan m a d n = true → Found e m a flag tail)
    (no : scan m a d n = false → ref m a = 0) :
    Loop e m a flag tail d n := by
  have cap := he.small
  induction n generalizing d with
  | zero =>
    intro s15 H15 nd buf tag len cut cur hi
    have miss := no rfl
    rw [walkLog]
    let s16 := (put s15 14 (addr (d+8))).advancePC
    obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 14 (addr (d+8))
      (by decide) (by decide) (immOp .ADD 14 15 8) rfl (by
        rw [inc15]
        rw [cur,← BitVec.ofNat_add])
      (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
    let s17 := (s16.setPState (AddWithCarry64 (addr (d+8)) (~~~(addr (d+8*0))) true).2).advancePC
    have step16 : Fragment e s16 s17 (quiet e 16) :=
      one (s := s16) (i := ⟨16,by decide⟩) ha.1 (H16.mem.symm ▸ ha.2.loaded) H16.running H16.pc
        rfl rfl (by
          change e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 13)) s16 = _
          rw [cmpStep]
          simp (config := {decide := true}) only [s16, getPc, getPS, getNext, getPutSame, getPutOther, s17, hi] <;> rfl)
        (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    have H17 : Ready e a 17 s17 := H16.flags _
    have step17 : Fragment e s17 (e.prog.evalInst (.bCond .HI 52) s17) (quiet e 17) :=
      one (s := s17) (i := ⟨17,by decide⟩) ha.1 (H17.mem.symm ▸ ha.2.loaded) H17.running H17.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
    have br : e.prog.evalInst (.bCond .HI 52) s17 = s17.setPC (s17.pc+52) := by
      change (if ConditionHolds .HI (AddWithCarry64 (addr (d+8)) (~~~addr (d+8*0)) true).2 then
        s17.setPC (s17.pc+52) else s17.advancePC) = _
      rw [condHI,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d+8 < 2^64),
        Nat.mod_eq_of_lt (by omega : d+8*0 < 2^64)]
      split <;> first | rfl | simp only [decide_eq_true_eq] at *;omega
    rw [br] at step17
    have H30 : Ready e a 30 (s17.setPC (s17.pc+52)) := H17.jump _ (by decide)
    obtain ⟨f,walk,post⟩ := failSearch he ha miss _ H30
    exact ⟨f,step15 _ _ (step16 _ _ (step17 _ _ (walk))),post⟩

  | succ n ih =>
    have next : ∀ (h : value m a d ≠ needle m a),
        Loop e m a flag tail (d+8) n := by
      intro h
      apply ih (d+8) (by omega) (by omega)
      · intro eq;apply yes;rw [scan,ite_eq_right h,eq]
      · intro eq;apply no;rw [scan,ite_eq_right h,eq]
    have found (eq : value m a d = needle m a) := yes (by rw [scan,ite_eq_left eq])
    intro s15 H15 nd buf tag len cut cur hi
    rw [walkLog]
    let s16 := (put s15 14 (addr (d+8))).advancePC
    obtain ⟨step15,H16⟩ := logicalStep ha (s := s15) H15 14 (addr (d+8))
      (by decide) (by decide) (immOp .ADD 14 15 8) rfl (by
        rw [inc15]
        rw [cur,← BitVec.ofNat_add])
      (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) rfl rfl
    let s17 := (s16.setPState (AddWithCarry64 (addr (d+8)) (~~~(addr (d+8*(n+1)))) true).2).advancePC
    have step16 : Fragment e s16 s17 (quiet e 16) :=
      one (s := s16) (i := ⟨16,by decide⟩) ha.1 (H16.mem.symm ▸ ha.2.loaded) H16.running H16.pc
        rfl rfl (by
          change e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 13)) s16 = _
          rw [cmpStep]
          simp (config := {decide := true}) only [s16, getPc, getPS, getNext, getPutSame, getPutOther, s17, hi] <;> rfl)
        (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
    have H17 : Ready e a 17 s17 := H16.flags _
    have step17 : Fragment e s17 (e.prog.evalInst (.bCond .HI 52) s17) (quiet e 17) :=
      one (s := s17) (i := ⟨17,by decide⟩) ha.1 (H17.mem.symm ▸ ha.2.loaded) H17.running H17.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
    have br : e.prog.evalInst (.bCond .HI 52) s17 = s17.advancePC := by
      change (if ConditionHolds .HI (AddWithCarry64 (addr (d+8)) (~~~addr (d+8*(n+1))) true).2 then
        s17.setPC (s17.pc+52) else s17.advancePC) = _
      rw [condHI,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : d+8 < 2^64),
        Nat.mod_eq_of_lt (by omega : d+8*(n+1) < 2^64)]
      split <;> first | rfl | simp only [decide_eq_true_eq] at *;omega
    rw [br] at step17

    let s18 := s17.advancePC
    have H18 : Ready e a 18 s18 := H17.follow
    let s19 := (put s18 14 (addr (value m a d))).advancePC
    have loc : get s18 1 + (get s18 15 <<< (0 : Nat)) = addr (base a+d) := by
      simp (config := {decide := true}) only [s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, cur, buf, BitVec.shiftLeft_zero, BitVec.ofNat_add]
    have readable : s18.mem.canRead (get s18 1 + (get s18 15 <<< (0 : Nat))) 8 = true := by
      rw [loc,H18.mem]
      apply canRead8_of_canRead1
      intro j hj
      apply ha.2.readPerm
      apply Or.inr
      rw [base,Nat.add_assoc]
      exact addr_within_sub he.recordFit (by unfold extent;omega : 16+d+8 ≤ extent a) hj
    have step18 : Fragment e s18 s19 (readLog e 18 (base a+d)) := by
      apply one (i := ⟨18,by decide⟩) ha.1 (H18.mem.symm ▸ ha.2.loaded) H18.running H18.pc rfl rfl
      · change e.prog.evalInst indexed s18 = _
        rw [indexedStep _ _ readable,loc,H18.mem,uintRead e ha]; rfl
      · exact Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,by rw [show instrs[18]! = indexed from rfl,
          indexedAccess,loc],rfl⟩
    have H19 : Ready e a 19 s19 := H18.next _ _ (by decide)
    let s20 := (s19.setPState (AddWithCarry64 (addr (value m a d)) (~~~(addr (needle m a))) true).2).advancePC
    have step19 : Fragment e s19 s20 (quiet e 19) :=
      one (s := s19) (i := ⟨19,by decide⟩) ha.1 (H19.mem.symm ▸ ha.2.loaded) H19.running H19.pc
        rfl rfl (by
          change e.prog.evalInst (regOp .SUBS .xzr (r 14) (r 0)) s19 = _
          rw [cmpStep]
          simp (config := {decide := true}) only [s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, s20, nd] <;> rfl)
        (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
    have H20 : Ready e a 20 s20 := H19.flags _
    have step20 : Fragment e s20 (e.prog.evalInst (.bCond .EQ 12) s20) (quiet e 20) :=
      one (s := s20) (i := ⟨20,by decide⟩) ha.1 (H20.mem.symm ▸ ha.2.loaded) H20.running H20.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
    rw [decideEQ _ _ (addr (value m a d)) (addr (needle m a)) _ rfl] at step20
    simp only [equalWord] at step20
    by_cases eq : value m a d = needle m a
    case pos =>
      rw [ite_eq_left eq] at step20 ⊢
      have H23 : Ready e a 23 (s20.setPC (s20.pc+12)) := H20.jump _ (by decide)
      obtain ⟨f,walk,post⟩ := found eq _ H23
        (by simp (config := {decide := true}) only [s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut] <;> rfl)
        (by simp (config := {decide := true}) only [s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut] <;> rfl)
        (by simp (config := {decide := true}) only [s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut] <;> rfl)
        (by simp (config := {decide := true}) only [s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut] <;> rfl)
        (by simp (config := {decide := true}) only [s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut] <;> rfl)
      exact ⟨f,step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (walk)))))),post⟩

    rw [ite_eq_right eq] at step20 ⊢
    let s21 := s20.advancePC
    have H21 : Ready e a 21 s21 := H20.follow
    let s22 := (put s21 15 (addr (d+8))).advancePC
    obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 15 (addr (d+8))
      (by decide) (by decide) (immOp .ADD 15 15 8) rfl (by
        rw [inc21]
        simp (config := {decide := true}) only [s21, s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, s22, cur, BitVec.ofNat_add] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
    have step22 : Fragment e s22 (s22.setPC (s22.pc+(-28))) (quiet e 22) :=
      one (s := s22) (i := ⟨22,by decide⟩) ha.1 (H22.mem.symm ▸ ha.2.loaded) H22.running H22.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
    let s23 := s22.setPC (s22.pc+(-28))
    have H23 : Ready e a 15 s23 := H22.jump _ (by decide)
    have endEq : d+8+8*n = d+8*(n+1) := by omega
    obtain ⟨f,walk,post⟩ := next eq _ H23
        (by simp (config := {decide := true}) only [s23, s22, s21, s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s23, s22, s21, s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s23, s22, s21, s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s23, s22, s21, s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s23, s22, s21, s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s23, s22, s21, s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
        (by simp (config := {decide := true}) only [s23, s22, s21, s20, s19, s18, s17, s16, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi, endEq] <;> rfl)
    exact ⟨f,step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (walk)))))))),post⟩


private theorem beginSearch {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a)
    (flag : Nat) (tail : List Event) (start n : Nat)
    (fit : (start+228)+8*n ≤ total a) (aligned : start % 4 = 0)
    (offset : u32At m (base a+start) = 228)
    (yes : scan m a (start+228) n = true → Found e m a flag tail)
    (no : scan m a (start+228) n = false → ref m a = 0) :
    Begin e m a flag tail start n := by
  have cap := he.small
  intro s10 H10 nd buf tag len cut lo hi
  let s11 := (s10.setPState (AddWithCarry64 (addr (start)) (~~~(addr (start+228+8*n))) true).2).advancePC
  have step10 : Fragment e s10 s11 (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) ha.1 (H10.mem.symm ▸ ha.2.loaded) H10.running H10.pc
      rfl rfl (by
        change e.prog.evalInst (regOp .SUBS .xzr (r 12) (r 13)) s10 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [getPc, getPS, getNext, getPutSame, getPutOther, s11, lo, hi] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have H11 : Ready e a 11 s11 := H10.flags _
  have step11 : Fragment e s11 (e.prog.evalInst (.bCond .CS 76) s11) (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) ha.1 (H11.mem.symm ▸ ha.2.loaded) H11.running H11.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  rw [decideCS _ _ (addr start) (addr (start+228+8*n)) _ rfl,BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : start < 2^64),
    Nat.mod_eq_of_lt (by omega : start+228+8*n < 2^64),ite_eq_right (by omega)] at step11
  let s12 := s11.advancePC
  have H12 : Ready e a 12 s12 := H11.follow
  let s13 := (put s12 14 (addr (base a+start))).advancePC
  obtain ⟨step12,H13⟩ := logicalStep ha (s := s12) H12 14 (addr (base a+start))
    (by decide) (by decide) (regOp .ADD (r 14) (r 1) (r 12)) rfl (by
      rw [addRegStep]
      simp (config := {decide := true}) only [s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s13, buf, lo, ← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) rfl rfl
  let s14 := (put s13 15 (addr (u32At m (base a+start)))).advancePC
  obtain ⟨step13,H14⟩ := shortStep ha (s := s13) H13 15 14 0 (base a+start)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, show addr 0 = 0#64 from rfl, BitVec.add_zero])
    (fun j hj => by
      apply Or.inr
      have hf := he.recordFit
      unfold Fits extent at hf
      unfold Within base extent
      rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega)
  let s15 := (put s14 15 (addr (start+228))).advancePC
  obtain ⟨step14,H15⟩ := logicalStep ha (s := s14) H14 15 (addr (start+228))
    (by decide) (by decide) (regOp .ADD (r 15) (r 12) (r 15)) rfl (by
      rw [addRegStep]
      simp (config := {decide := true}) only [s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, s15, lo, offset, ← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := loop he ha flag tail (start+228) n fit (by omega) yes no _ H15
      (by simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi] <;> rfl)
      (by simp (config := {decide := true}) only [s15, s14, s13, s12, s11, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, hi] <;> rfl)
  exact ⟨f,step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (walk))))),post⟩

private theorem later {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (first : scan m a 236 a.first = true) :
    Found e m a 0 (secondLog e m a) := by
  have b : Begin e m a 1 (hitLog e a) (mid a) a.second := by
    apply beginSearch he ha _ _ _ _ (by unfold total;omega) (layout he).2.2.2.1 he.data2
    · intro h
      apply succeed he ha
      simp only [ref,first,h,ite_true]
    · intro h
      simp only [ref,first,h,Bool.false_eq_true,ite_true,ite_false]
  intro s23 H23 nd buf tag len cut
  have step23 : Fragment e s23 s23.advancePC (quiet e 23) :=
    one (s := s23) (i := ⟨23,by decide⟩) ha.1 (H23.mem.symm ▸ ha.2.loaded) H23.running H23.pc
      rfl rfl (by change e.prog.evalInst (.cbz .W64 true (r 7) 20) s23 = _;simp [Program.evalInst,execInstWithSvc,State.readReg,show s23.readReg64 (r 7) = _ from tag,addr] <;> rfl) (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  let s24 := s23.advancePC
  have H24 := H23.follow
  let s25 := (put s24 7 (1#64)).advancePC
  obtain ⟨step24,H25⟩ := logicalStep ha (s := s24) H24 7 (1#64)
    (by decide) (by decide) (movZ 7 1) rfl (by
      exact movZStep _ _ 7 1)
    (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl
  let s26 := (put s25 12 (get s25 11)).advancePC
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 12 (get s25 11)
    (by decide) (by decide) (copyReg 12 11) rfl (by
      exact copyStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  let s27 := (put s26 13 (get s26 9)).advancePC
  obtain ⟨step26,H27⟩ := logicalStep ha (s := s26) H26 13 (get s26 9)
    (by decide) (by decide) (copyReg 13 9) rfl (by
      exact copyStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) rfl rfl
  have step27 : Fragment e s27 (s27.setPC (s27.pc+(-68))) (quiet e 27) :=
    one (s := s27) (i := ⟨27,by decide⟩) ha.1 (H27.mem.symm ▸ ha.2.loaded) H27.running H27.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  let s28 := s27.setPC (s27.pc+(-68))
  have H28 : Ready e a 10 s28 := H27.jump _ (by decide)
  obtain ⟨f,walk,post⟩ := b _ H28
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, total] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, getPc, getPS, getNext, getPutSame, getPutOther, nd, buf, tag, len, cut, total] <;> rfl)
  exact ⟨f,step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (walk))))),post⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  have H0 : Ready e a 0 e.state := by
    exact ⟨by simpa [pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  let s0 := e.state
  have idx : get s0 0 = addr a.index := ha.2.argRegs 0 (by simp [argsList])
  have recPtr : get s0 1 = addr a.record := ha.2.argRegs 1 (by simp [argsList])
  have cap := he.small
  have fit := layout he
  have b : Begin e m a 0 (secondLog e m a) 8 a.first := by
    apply beginSearch he ha _ _ _ _ (by unfold total mid;omega) (by decide) he.data1
    · exact later he ha
    · intro h
      simp only [ref,h,Bool.false_eq_true,ite_false]
  let s1 := (put s0 0 (addr (needle m a))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha H0 0 0 0 a.index (by decide) (by decide) rfl
    (by change get s0 0 + 0#64 = _;rw [idx,BitVec.add_zero])
    (fun _ hj => Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) hj))
  let s2 := (put s1 9 (addr (u64At m (a.record+8)))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 9 1 8 (a.record+8) (by decide) (by decide) rfl
    (by simp (config := {decide := true}) only [s1,getNext,getPutOther,recPtr,← BitVec.ofNat_add])
    (fun _ hj => Or.inr (addr_within_sub he.recordFit (by unfold extent;omega : 8+8 ≤ extent a) hj))
  let s3 := (put s2 1 (addr (base a))).advancePC
  obtain ⟨step2,H3⟩ := logicalStep ha (s := s2) H2 1 (addr (base a))
    (by decide) (by decide) (immOp .ADD 1 1 16) rfl (by
      rw [inc2]
      simp (config := {decide := true}) only [s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s3, base, recPtr, ← BitVec.ofNat_add])
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) rfl rfl
  let s4 := (s3.setPState (AddWithCarry64 (addr (total a)) (~~~8#64) true).2).advancePC
  have step3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 (H3.mem.symm ▸ ha.2.loaded) H3.running H3.pc
      rfl rfl (by
        change (s3.setPState (AddWithCarry64 (get s3 9) (~~~8#64) true).2).advancePC = _
        simp (config := {decide := true}) only [s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, s4, he.length])
      (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  have H4 : Ready e a 4 s4 := H3.flags _
  have step4 : Fragment e s4 (e.prog.evalInst (.bCond .CC 104) s4) (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 (H4.mem.symm ▸ ha.2.loaded) H4.running H4.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  have br : e.prog.evalInst (.bCond .CC 104) s4 = s4.advancePC := by
    change (if ConditionHolds .CC (AddWithCarry64 (addr (total a)) (~~~8#64) true).2 then
      s4.setPC (s4.pc+104) else s4.advancePC) = _
    simp only [condCC,decide_eq_true_eq,BitVec.lt_def]
    apply ite_eq_right
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : total a < 2^64)]
    change ¬total a < 8
    omega
  rw [br] at step4
  let s5 := s4.advancePC
  have H5 : Ready e a 5 s5 := H4.follow
  let s6 := (put s5 10 (addr (u32At m (base a)))).advancePC
  obtain ⟨step5,H6⟩ := shortStep ha (s := s5) H5 10 1 0 (base a)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, show addr 0 = 0#64 from rfl, BitVec.add_zero])
    (fun j hj => by
      apply Or.inr
      have hf := he.recordFit
      unfold Fits extent at hf
      unfold Within base extent
      rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega)
  let s7 := (put s6 11 (addr (u32At m (base a+4)))).advancePC
  obtain ⟨step6,H7⟩ := shortStep ha (s := s6) H6 11 1 4 (base a+4)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, ← BitVec.ofNat_add])
    (fun j hj => by
      apply Or.inr
      have hf := he.recordFit
      unfold Fits extent at hf
      unfold Within base extent
      rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega)
  let s8 := (put s7 12 (get s7 10)).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 12 (get s7 10)
    (by decide) (by decide) (copyReg 12 10) rfl (by
      exact copyStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 13 (get s8 11)).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 13 (get s8 11)
    (by decide) (by decide) (copyReg 13 11) rfl (by
      exact copyStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  let s10 := (put s9 7 (0#64)).advancePC
  obtain ⟨step9,H10⟩ := logicalStep ha (s := s9) H9 7 (0#64)
    (by decide) (by decide) (movZ 7 0) rfl (by
      exact movZStep _ _ 7 0)
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := b _ H10
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.off1, he.off2, he.length, mid] <;> rfl)
      (by simp (config := {decide := true}) only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getPc, getPS, getNext, getPutSame, getPutOther, he.off1, he.off2, he.length, mid] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (walk)))))))))),post⟩


structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ x = ⟨false,addr a.index,8⟩ ∨
      ∃ d n, d+n ≤ extent a ∧ x = ⟨false,addr (a.record+d),n⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ x = ⟨false,addr a.index,8⟩ ∨
      ∃ d n, d+n ≤ extent a ∧ x = ⟨false,addr (a.record+d),n⟩) :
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


private theorem Safe.idx {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) :
    Safe e a (readLog e i a.index :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl (List.mem_singleton.mp hx)))

private theorem Safe.short {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+4 ≤ extent a) :
    Safe e a (shortLog e i (a.record+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,4,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.long {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ extent a) :
    Safe e a (readLog e i (a.record+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,8,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {i n : Nat}
    (h : Safe e a l i) (le : i ≤ n) : Safe e a l n :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 33).skip 32
  exact tail.add 31 [⟨true,addr a.out,8⟩] (by simp)

private theorem safeSearch (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (tail : List Event) (k : Nat) (ok : Safe e a tail k) (cap : 4 ≤ k)
    (d n : Nat) (fit : d+8*n ≤ total a) :
    Safe e a (walkLog e m a tail d n) (8*n+k+3) := by
  induction n generalizing d with
  | zero =>
    rw [walkLog,missLog]
    exact (((((safeFinish e a).skip 30).skip 17).skip 16).skip 15).raise (by omega)
  | succ n ih =>
    rw [walkLog]
    have more := ih (d+8) (by omega)
    split
    · have safe := ((((((ok.skip 20).skip 19).long 18 (16+d) (by unfold extent;omega)).skip 17).skip 16).skip 15)
      simp only [base,Nat.add_assoc] at safe ⊢
      exact safe.raise (by omega)
    · have safe := ((((((((more.skip 22).skip 21).skip 20).skip 19).long 18 (16+d) (by unfold extent;omega)).skip 17).skip 16).skip 15)
      simp only [base,Nat.add_assoc] at safe ⊢
      exact safe.raise (by omega)

private theorem safeBegin (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (tail : List Event) (k : Nat) (ok : Safe e a tail k) (cap : 4 ≤ k)
    (start n : Nat) (fit : start+228+8*n ≤ total a) :
    Safe e a (beginLog e m a tail start n) (8*n+k+8) := by
  have more := safeSearch e m a tail k ok cap (start+228) n fit
  have safe := (((((more.skip 14).short 13 (16+start) (by unfold extent;omega)).skip 12).skip 11).skip 10)
  simp only [beginLog,base,Nat.add_assoc] at safe ⊢
  exact safe.raise (by omega)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have hit : Safe e a (hitLog e a) 6 := ((((safeFinish e a).skip 29).skip 28).skip 23)
  have later := safeBegin e m a _ _ hit (by decide) (mid a) a.second (by unfold total;omega)
  have second : Safe e a (secondLog e m a) (8*a.second+19) :=
    (((((later.skip 27).skip 26).skip 25).skip 24).skip 23)
  have more := safeBegin e m a _ _ second (by omega) 8 a.first (by unfold total mid;omega)
  have limit : 464 ≤ total a := by unfold total mid;omega
  have safe := ((((((((((more.skip 9).skip 8).skip 7).short 6 20 (by unfold extent;omega)).short 5 16 (by unfold extent;omega)).skip 4).skip 3).skip 2).long 1 8 (by unfold extent;omega)).idx 0)
  simp only [footprint,base,Nat.add_assoc,Nat.reduceAdd] at safe ⊢
  exact safe.raise (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | rfl | ⟨d,n,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  · have lt : j < n := List.mem_range.mp hj
    have fit : a.record + extent a ≤ 2^64 := he.recordFit
    apply Or.inr
    change Within a.record (extent a) (addr (a.record+d) + addr j)
    rw [← BitVec.ofNat_add]
    simp only [Within,addr,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,_,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨⟨status,out⟩, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


theorem sameLogAt {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hb : e₁.base = e₂.base) (hs : e₁.state.sp = e₂.state.sp)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have nd : needle m₁ a = needle m₂ a := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.index+j) = addr a.index + addr j from BitVec.ofNat_add ..]
    exact Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) hj)
  have val (d : Nat) (fit : d+8 ≤ total a) : value m₁ a d = value m₂ a d := by
    unfold value base
    rw [Nat.add_assoc]
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (a.record+(16+d)+j) = addr (a.record+(16+d)) + addr j from BitVec.ofNat_add ..]
    have hd : 16+d+8 ≤ extent a := by unfold extent;omega
    exact Or.inr (addr_within_sub he.recordFit hd hj)
  have aux (l₁ l₂ : List Event) (same : l₁ = l₂) (d n : Nat) (fit : d+8*n ≤ total a) :
      walkLog e₁ m₁ a l₁ d n = walkLog e₂ m₂ a l₂ d n := by
    subst l₁
    induction n generalizing d with
    | zero => simp only [walkLog,missLog,quiet,shortLog,readLog,finishLog,pcAt,hb,hs]
    | succ n ih =>
      have next := ih (d+8) (by omega)
      simp only [walkLog,nd,val d (by omega),next,quiet,shortLog,readLog,finishLog,pcAt,hb,hs]
  have hit : hitLog e₁ a = hitLog e₂ a := by simp only [hitLog,quiet,shortLog,readLog,finishLog,pcAt,hb,hs]
  have second : secondLog e₁ m₁ a = secondLog e₂ m₂ a := by
    have later := aux _ _ hit (mid a+228) a.second (by unfold total;omega)
    simp only [secondLog,beginLog,later,quiet,shortLog,readLog,finishLog,pcAt,hb,hs]
  have first := aux _ _ second (8+228) a.first (by unfold total mid;omega)
  simp only [footprint,beginLog,first,quiet,shortLog,readLog,finishLog,pcAt,hb,hs]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLogAt he₁ hp.1 hp.2.2.2.2.2.1 hm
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

abbrev ControlTrace := Lantern.Reference.ProduceInSlashing.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLogAt he₁ hp.1 hp.2.2.2.2.2.1 hm)

private def sampleArgs : Args := ⟨0x2000038, 0x2010000, 0x2100000, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2010008 then 208 else
  if p.toNat = 0x2010009 then 1 else
  if p.toNat = 0x2010010 then 8 else
  if p.toNat = 0x2010014 then 236 else
  if p.toNat = 0x2010018 then 228 else
  if p.toNat = 0x20100fc then 228 else
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 136 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.index)).write 1 (addr sampleArgs.record)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 136
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 136 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 136),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 136 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 136 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 136))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 136 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 480) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.ProduceInSlashing
