import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ProduceTakesSlashing
import LanternModels.ARM64.lantern_produce_takes_slashingImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.ProduceTakesSlashing

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceTakesSlashing
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := budget a

abbrev words := lantern_produce_takes_slashing.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev shortField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W32 .W32 false (r dst) (.Offset (r base) off)
private abbrev cmpImm (d : Nat) (x : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr (r d) x false
private def publish : Instr := .str .X64 (r 9) (.Offset (r 3) 0)

def instrs : Array Instr :=
  #[field 7 1 0,cmpImm 7 464,.bCond .CC (220),
    .logicalImm .W64 .AND (r 9) (r 7) 7,.cbz .W64 true (r 9) 212,shortField 9 0 0,
    cmpImm 9 8,.bCond .NE (200),shortField 5 0 4,
    cmpImm 5 236,.bCond .CC (188),.logicalImm .W64 .AND (r 9) (r 5) 7,
    cmpImm 9 4,.bCond .NE (176),immOp .ADD 6 5 228,
    regOp .SUBS .xzr (r 6) (r 7),.bCond .HI (164),shortField 9 0 8,
    cmpImm 9 228,.bCond .NE (152),regOp .ADD (r 9) (r 0) (r 5),
    shortField 9 9 0,cmpImm 9 228,.bCond .NE (136),
    movZ 4 236,field 8 1 8,regOp .SUBS .xzr (r 4) (r 5),
    .bCond .CS (120),regOp .SUBS .xzr (r 6) (r 7),.bCond .CS (112),
    regOp .ADD (r 9) (r 0) (r 4),field 9 9 0,regOp .ADD (r 10) (r 0) (r 6),
    field 10 10 0,regOp .SUBS .xzr (r 9) (r 10),.bCond .CC (72),
    .bCond .HI (76),movZ 11 0,regOp .SUBS .xzr (r 11) (r 8),
    .bCond .CS (80),regOp .ADD (r 12) (r 2) (r 11),field 13 12 0,
    cmpImm 13 5,.bCond .NE (16),field 13 12 24,
    regOp .SUBS .xzr (r 13) (r 9),.bCond .EQ (24),field 13 12 8,
    immOp .ADD 13 13 23,.logicalImm .W64 .AND (r 13) (r 13) (-8),regOp .ADD (r 11) (r 11) (r 13),
    .b (-52),immOp .ADD 6 6 8,immOp .ADD 4 4 8,
    .b (-112),immOp .ADD 6 6 8,.b (-120),
    movZ 9 0,.b (8),movZ 9 1,
    publish,movZ 0 0,retInst]

theorem decoded (i : Fin 63) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 252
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 63} (pc : s.pc = pcAt e i.val) :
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
    (hc : s.mem.canWrite (get s 3) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 3) (get s 9))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 3#5)) 8 = true at hc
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
  have hsize : e.prog.code.length = 252 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 252 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 63}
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
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 60,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 61, quiet e 62]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 60 b)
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
  have pc : c.pc = pcAt e 61 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 62 := advancePcAt (s := put c 0 0) pc
  have out := h.out
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 3) 8 = true := by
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
  have hit := fetch (s := d) (i := ⟨62,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 62 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 60,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨60,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 3)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 61) :=
    one (s := c) (i := ⟨61,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_⟩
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
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 3) :
    Ready e a (i+1) (put s dst v).advancePC := by
  refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
  · have ne : 3#5 ≠ BitVec.ofNat 5 dst := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne,h.out]
  · intro j lo up
    rw [getNext,getPutOther _ _ _ _ (apartReg lo up small.1),h.saved j lo up]

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 3)
    (hi : i < 63) (op : instrs[i]! = field dst base (addr off))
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
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 3)
    (hi : i < 63) (op : instrs[i]! = shortField dst base (addr off))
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
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 3)
    (hi : i < 63) (op : Instr) (hw : instrs[i]! = op)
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

theorem zeroBranch (p : Program) (s : State) (nz : Bool) (reg : Nat) (disp : BitVec 64)
    (take : Bool) (hc : ((s.readReg64 (r reg) != 0) == nz) = take) :
    p.evalInst (.cbz .W64 nz (r reg) disp) s =
      s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> cases nz <;> simp_all [Program.evalInst, execInstWithSvc,
    State.readReg, State.advancePC, State.setPC, beq_iff_eq, bne_iff_ne]

theorem condBranch (p : Program) (s : State) (cc : CondCode) (disp : BitVec 64)
    (take : Bool) (hc : ConditionHolds cc s.pstate = take) :
    p.evalInst (.bCond cc disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, hc]



private theorem cmpIStep (p : Program) (s : State) (d : Nat) (v : BitVec 12) :
    p.evalInst (cmpImm d v) s =
    (s.setPState (AddWithCarry64 (get s d) (~~~(v.zeroExtend 64)) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

private theorem incStep (p : Program) (s : State) (d x : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD d x v) s =
    (put s d (get s x + v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]
  <;> rfl

private theorem maskStep (p : Program) (s : State) (d x : Nat) (v : BitVec 64) :
    p.evalInst (.logicalImm .W64 .AND (r d) (r x) v) s =
    (put s d (get s x &&& v)).advancePC := by
  rfl

private theorem condCS (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) := by
  change (AddWithCarry64 x (~~~y) true).2.c = _
  rw [subC]

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  exact congrArg Bool.not (condEQ x y)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args}

def observe (e : Env) (a : Args) (r : Row) : Event :=
  ⟨pcAt e r.1,e.state.sp,match r.2 with
    | .quiet => []
    | .src d k => [⟨false,addr (a.bytes+d),k⟩]
    | .len d => [⟨false,addr (a.lengths+d),8⟩]
    | .draftWord d => [⟨false,addr (a.records+d),8⟩]
    | .flag => [⟨true,addr a.out,8⟩], none⟩

def footprint (e : Env) (a : Args) := (path .arm a).map (observe e a)

private theorem putReg {s : State} {i : Nat} {ev : Event} {d : Nat} {x : BitVec 64}
    (h : let b := (put s d x).advancePC
         Fragment e s b ev ∧ Ready e a (i+1) b) (small : d < 18) :
    ∃ b, Fragment e s b ev ∧ Ready e a (i+1) b ∧ get b d = x ∧
      ∀ k, k < 31 → k ≠ d → get b k = get s k := by
  refine ⟨_,h.1,h.2,?_,?_⟩
  · rw [getNext,getPutSame _ _ _ (by intro eq; have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at this;omega)]
  · intro k hk ne
    rw [getNext,getPutOther]
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at this
    omega

private theorem cmpReg (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (op : Instr) (hi : i < 63) (hw : instrs[i]! = op) (flags : PState)
    (step : e.prog.evalInst op s = (s.setPState flags).advancePC)
    (hx : isReturn op = false) (hy : isCall op = false)
    (eq : event op s = quiet e i) :
    ∃ b, Fragment e s b (quiet e i) ∧ Ready e a (i+1) b ∧ b.pstate = flags ∧
      ∀ k, get b k = get s k := by
  refine ⟨_,?_,h.flags flags,rfl,fun _ => rfl⟩
  apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
  all_goals rw [hw] <;> assumption

private theorem takeBranch (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (op : Instr) (hi : i < 63) (hw : instrs[i]! = op) (target : Nat)
    (step : e.prog.evalInst op s = s.setPC (pcAt e target))
    (hx : isReturn op = false) (hy : isCall op = false)
    (eq : event op s = quiet e i) :
    ∃ b, Fragment e s b (quiet e i) ∧ Ready e a target b ∧ b.pstate = s.pstate ∧
      ∀ k, get b k = get s k := by
  refine ⟨s.setPC (pcAt e target),?_,⟨rfl,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩,rfl,fun _ => rfl⟩
  apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
  all_goals rw [hw] <;> assumption

private theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

private theorem addrSum (x y : Nat) : addr x + addr y = addr (x+y) := by
  simp only [addr,BitVec.ofNat_add]


private theorem withinRead {base off j len n : Nat} (hf : Fits base len)
    (ho : off + n ≤ len) (hj : j < n) :
    Within base len (addr (base + off) + addr j) := by
  rw [addrSum]
  unfold Fits at hf
  unfold Within
  rw [addrVal (by omega)]
  omega

private def W (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun k n rows => match k with
  | .p0 => ∀ s, Ready e a 0 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      Runs e m a s n (rows.map (observe e a))
  | .p1 => ∀ s, Ready e a 3 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      get s 7 = addr (a.size) →
      Runs e m a s n (rows.map (observe e a))
  | .p2 => ∀ s, Ready e a 5 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      get s 7 = addr (a.size) →
      Runs e m a s n (rows.map (observe e a))
  | .p3 => ∀ s, Ready e a 8 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      get s 7 = addr (a.size) →
      Runs e m a s n (rows.map (observe e a))
  | .p4 => ∀ s, Ready e a 11 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      get s 7 = addr (a.size) → get s 5 = addr (a.mid) →
      Runs e m a s n (rows.map (observe e a))
  | .p5 => ∀ s, Ready e a 14 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      get s 7 = addr (a.size) → get s 5 = addr (a.mid) →
      Runs e m a s n (rows.map (observe e a))
  | .p6 => ∀ s, Ready e a 17 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      get s 7 = addr (a.size) → get s 5 = addr (a.mid) → get s 6 = addr (a.mid+228) →
      Runs e m a s n (rows.map (observe e a))
  | .p7 => ∀ s, Ready e a 20 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      get s 7 = addr (a.size) → get s 5 = addr (a.mid) → get s 6 = addr (a.mid+228) →
      Runs e m a s n (rows.map (observe e a))
  | .p8 => ∀ s, Ready e a 24 s →
      get s 0 = addr (a.bytes) → get s 1 = addr (a.lengths) → get s 2 = addr (a.records) →
      get s 7 = addr (a.size) → get s 5 = addr (a.mid) → get s 6 = addr (a.mid+228) →
      Runs e m a s n (rows.map (observe e a))
  | .p9 i j => ∀ s, Ready e a 26 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) →
      Runs e m a s n (rows.map (observe e a))
  | .p10 i j => ∀ s, Ready e a 28 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) →
      Runs e m a s n (rows.map (observe e a))
  | .p11 i j => ∀ s, Ready e a 30 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) →
      Runs e m a s n (rows.map (observe e a))
  | .p12 i j x y => ∀ s, Ready e a 36 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) → get s 9 = addr (x) → s.pstate = (AddWithCarry64 (addr (x)) (~~~(addr (y))) true).2 →
      Runs e m a s n (rows.map (observe e a))
  | .p13 i j x => ∀ s, Ready e a 37 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) → get s 9 = addr (x) →
      Runs e m a s n (rows.map (observe e a))
  | .p14 i j x p => ∀ s, Ready e a 38 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) → get s 9 = addr (x) → get s 11 = addr (p) →
      Runs e m a s n (rows.map (observe e a))
  | .p15 i j x p => ∀ s, Ready e a 40 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) → get s 9 = addr (x) → get s 11 = addr (p) →
      Runs e m a s n (rows.map (observe e a))
  | .p16 i j x p => ∀ s, Ready e a 44 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) → get s 9 = addr (x) → get s 11 = addr (p) →
      get s 12 = addr (a.records+p) →
      Runs e m a s n (rows.map (observe e a))
  | .p17 i j x p => ∀ s, Ready e a 47 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) → get s 9 = addr (x) → get s 11 = addr (p) →
      get s 12 = addr (a.records+p) →
      Runs e m a s n (rows.map (observe e a))
  | .p18 i j => ∀ s, Ready e a 52 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) →
      Runs e m a s n (rows.map (observe e a))
  | .p19 i j => ∀ s, Ready e a 53 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) →
      Runs e m a s n (rows.map (observe e a))
  | .p20 i j => ∀ s, Ready e a 55 s →
      get s 0 = addr (a.bytes) → get s 2 = addr (a.records) → get s 7 = addr (a.size) →
      get s 5 = addr (a.mid) → get s 8 = addr (used a.draft) → get s 4 = addr (i) →
      get s 6 = addr (j) →
      Runs e m a s n (rows.map (observe e a))
  | .p21 => ∀ s, Ready e a 57 s →
      Runs e m a s n (rows.map (observe e a))
  | .p22 => ∀ s, Ready e a 59 s →
      Runs e m a s n (rows.map (observe e a))

private theorem checkSizeTo21 (ha : admitted e m a) (he : Entry m a) (test : a.size < 464)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p0) vout (checkSize .arm ++ tail) := by
  intro s0 H0 R0_0 R0_1 R0_2
  obtain ⟨s1,F1,H1,D1,K1⟩ := putReg
    (readStep ha H0 7 1 0 (a.lengths+(0)) (by decide) (by decide) rfl
      (by rw [R0_1,addrSum] <;> rfl)
      (fun _ hj => Or.inr (Or.inl (withinRead he.lengthsFit (by omega : 0+8 ≤ 16) hj)))) (by decide)
  have R1_7 : get s1 7 = addr (a.size) := by rw [D1,Nat.add_zero,he.sizeEq]
  obtain ⟨s2,F2,H2,C2,K2⟩ := cmpReg ha H1 (cmpImm 7 464) (by decide) rfl
    (AddWithCarry64 (addr (a.size)) (~~~(addr (464))) true).2 (by rw [cmpIStep,R1_7] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have small := he.small
  have B2 : ConditionHolds .CC s2.pstate = true := by
    rw [C2,condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.size) < 2^64), addrVal (by omega : (464) < 2^64)]
    omega
  obtain ⟨s3,F3,H3,Q3,K3⟩ := takeBranch ha H2 (.bCond .CC (220)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .CC _ true B2]
      change s2.setPC (s2.pc + (220)) = _
      rw [H2.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s3 H3
  exact ⟨f,F1 _ _ (F2 _ _ (F3 _ _ (walk))),post⟩

private theorem checkSizeTo1 (ha : admitted e m a) (he : Entry m a) (test : ¬(a.size < 464))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p1) vout tail) :
    (W e m a) (.p0) vout (checkSize .arm ++ tail) := by
  intro s0 H0 R0_0 R0_1 R0_2
  obtain ⟨s1,F1,H1,D1,K1⟩ := putReg
    (readStep ha H0 7 1 0 (a.lengths+(0)) (by decide) (by decide) rfl
      (by rw [R0_1,addrSum] <;> rfl)
      (fun _ hj => Or.inr (Or.inl (withinRead he.lengthsFit (by omega : 0+8 ≤ 16) hj)))) (by decide)
  have R1_7 : get s1 7 = addr (a.size) := by rw [D1,Nat.add_zero,he.sizeEq]
  obtain ⟨s2,F2,H2,C2,K2⟩ := cmpReg ha H1 (cmpImm 7 464) (by decide) rfl
    (AddWithCarry64 (addr (a.size)) (~~~(addr (464))) true).2 (by rw [cmpIStep,R1_7] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have small := he.small
  have B2 : ConditionHolds .CC s2.pstate = false := by
    rw [C2,condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.size) < 2^64), addrVal (by omega : (464) < 2^64)]
    omega
  obtain ⟨s3,F3,H3,Q3,K3⟩ := takeBranch ha H2 (.bCond .CC (220)) (by decide) rfl 3
    (by
      rw [condBranch _ _ .CC _ false B2]
      change s2.setPC (s2.pc + (4)) = _
      rw [H2.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s3 H3
    ((K3 0).trans ((K2 0).trans ((K1 0 (by decide) (by decide)).trans R0_0)))
    ((K3 1).trans ((K2 1).trans ((K1 1 (by decide) (by decide)).trans R0_1)))
    ((K3 2).trans ((K2 2).trans ((K1 2 (by decide) (by decide)).trans R0_2)))
    ((K3 7).trans ((K2 7).trans R1_7))
  exact ⟨f,F1 _ _ (F2 _ _ (F3 _ _ (walk))),post⟩

private theorem checkAlignmentTo21 (ha : admitted e m a) (_he : Entry m a) (test : a.size % 8 ≠ 0)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p1) vout (checkAlignment .arm ++ tail) := by
  intro s3 H3 R3_0 R3_1 R3_2 R3_7
  obtain ⟨s4,F4,H4,R4_9,K4⟩ := putReg
    (logicalStep ha H3 9 (addr (a.size % 8)) (by decide) (by decide) (.logicalImm .W64 .AND (r 9) (r 7) 7) rfl
      (by rw [maskStep,R3_7]; exact congrArg (fun w => (put s3 9 w).advancePC) (lowBits a.size))
      (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl) (by decide)
  have B4 : ((get s4 9 != 0) == true) = true := by
    rw [R4_9]
    change ((addr (a.size % 8) != addr 0) == true) = _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.size % 8) < 2^64), addrVal (by omega : (0) < 2^64)]
    omega
  obtain ⟨s5,F5,H5,Q5,K5⟩ := takeBranch ha H4 (.cbz .W64 true (r 9) 212) (by decide) rfl 57
    (by
      rw [zeroBranch _ _ true 9 212 true B4]
      change s4.setPC (s4.pc + (212)) = _
      rw [H4.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s5 H5
  exact ⟨f,F4 _ _ (F5 _ _ (walk)),post⟩

private theorem checkAlignmentTo2 (ha : admitted e m a) (_he : Entry m a) (test : ¬(a.size % 8 ≠ 0))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p2) vout tail) :
    (W e m a) (.p1) vout (checkAlignment .arm ++ tail) := by
  intro s3 H3 R3_0 R3_1 R3_2 R3_7
  obtain ⟨s4,F4,H4,R4_9,K4⟩ := putReg
    (logicalStep ha H3 9 (addr (a.size % 8)) (by decide) (by decide) (.logicalImm .W64 .AND (r 9) (r 7) 7) rfl
      (by rw [maskStep,R3_7]; exact congrArg (fun w => (put s3 9 w).advancePC) (lowBits a.size))
      (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) rfl rfl) (by decide)
  have B4 : ((get s4 9 != 0) == true) = false := by
    rw [R4_9]
    change ((addr (a.size % 8) != addr 0) == true) = _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.size % 8) < 2^64), addrVal (by omega : (0) < 2^64)]
    omega
  obtain ⟨s5,F5,H5,Q5,K5⟩ := takeBranch ha H4 (.cbz .W64 true (r 9) 212) (by decide) rfl 5
    (by
      rw [zeroBranch _ _ true 9 212 false B4]
      change s4.setPC (s4.pc + (4)) = _
      rw [H4.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s5 H5
    ((K5 0).trans ((K4 0 (by decide) (by decide)).trans R3_0))
    ((K5 1).trans ((K4 1 (by decide) (by decide)).trans R3_1))
    ((K5 2).trans ((K4 2 (by decide) (by decide)).trans R3_2))
    ((K5 7).trans ((K4 7 (by decide) (by decide)).trans R3_7))
  exact ⟨f,F4 _ _ (F5 _ _ (walk)),post⟩

private theorem checkFirstTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : a.firstOffset ≠ 8)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p2) vout (checkFirst .arm ++ tail) := by
  intro s5 H5 R5_0 R5_1 R5_2 R5_7
  obtain ⟨s6,F6,H6,D6,K6⟩ := putReg
    (shortStep ha H5 9 0 0 (a.bytes+(0)) (by decide) (by decide) rfl
      (by rw [R5_0,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by omega : 0+4 ≤ a.size) hj))) (by decide)
  have R6_9 : get s6 9 = addr (a.firstOffset) := by rw [D6,Nat.add_zero,(he.offsets h0).1]
  obtain ⟨s7,F7,H7,C7,K7⟩ := cmpReg ha H6 (cmpImm 9 8) (by decide) rfl
    (AddWithCarry64 (addr (a.firstOffset)) (~~~(addr (8))) true).2 (by rw [cmpIStep,R6_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have small := u32At_lt m a.bytes
  rw [(he.offsets h0).1] at small
  have B7 : ConditionHolds .NE s7.pstate = true := by
    rw [C7,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.firstOffset) < 2^64), addrVal (by omega : (8) < 2^64)]
    omega
  obtain ⟨s8,F8,H8,Q8,K8⟩ := takeBranch ha H7 (.bCond .NE (200)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .NE _ true B7]
      change s7.setPC (s7.pc + (200)) = _
      rw [H7.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s8 H8
  exact ⟨f,F6 _ _ (F7 _ _ (F8 _ _ (walk))),post⟩

private theorem checkFirstTo3 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : ¬(a.firstOffset ≠ 8))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p3) vout tail) :
    (W e m a) (.p2) vout (checkFirst .arm ++ tail) := by
  intro s5 H5 R5_0 R5_1 R5_2 R5_7
  obtain ⟨s6,F6,H6,D6,K6⟩ := putReg
    (shortStep ha H5 9 0 0 (a.bytes+(0)) (by decide) (by decide) rfl
      (by rw [R5_0,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by omega : 0+4 ≤ a.size) hj))) (by decide)
  have R6_9 : get s6 9 = addr (a.firstOffset) := by rw [D6,Nat.add_zero,(he.offsets h0).1]
  obtain ⟨s7,F7,H7,C7,K7⟩ := cmpReg ha H6 (cmpImm 9 8) (by decide) rfl
    (AddWithCarry64 (addr (a.firstOffset)) (~~~(addr (8))) true).2 (by rw [cmpIStep,R6_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  have small := u32At_lt m a.bytes
  rw [(he.offsets h0).1] at small
  have B7 : ConditionHolds .NE s7.pstate = false := by
    rw [C7,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.firstOffset) < 2^64), addrVal (by omega : (8) < 2^64)]
    omega
  obtain ⟨s8,F8,H8,Q8,K8⟩ := takeBranch ha H7 (.bCond .NE (200)) (by decide) rfl 8
    (by
      rw [condBranch _ _ .NE _ false B7]
      change s7.setPC (s7.pc + (4)) = _
      rw [H7.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s8 H8
    ((K8 0).trans ((K7 0).trans ((K6 0 (by decide) (by decide)).trans R5_0)))
    ((K8 1).trans ((K7 1).trans ((K6 1 (by decide) (by decide)).trans R5_1)))
    ((K8 2).trans ((K7 2).trans ((K6 2 (by decide) (by decide)).trans R5_2)))
    ((K8 7).trans ((K7 7).trans ((K6 7 (by decide) (by decide)).trans R5_7)))
  exact ⟨f,F6 _ _ (F7 _ _ (F8 _ _ (walk))),post⟩

private theorem checkMiddleTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : a.mid < 236)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p3) vout (checkMiddle .arm ++ tail) := by
  intro s8 H8 R8_0 R8_1 R8_2 R8_7
  obtain ⟨s9,F9,H9,D9,K9⟩ := putReg
    (shortStep ha H8 5 0 4 (a.bytes+(4)) (by decide) (by decide) rfl
      (by rw [R8_0,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by omega : 4+4 ≤ a.size) hj))) (by decide)
  have R9_5 : get s9 5 = addr (a.mid) := by rw [D9,(he.offsets h0).2]
  obtain ⟨s10,F10,H10,C10,K10⟩ := cmpReg ha H9 (cmpImm 5 236) (by decide) rfl
    (AddWithCarry64 (addr (a.mid)) (~~~(addr (236))) true).2 (by rw [cmpIStep,R9_5] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have small := u32At_lt m (a.bytes+4)
  rw [(he.offsets h0).2] at small
  have B10 : ConditionHolds .CC s10.pstate = true := by
    rw [C10,condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid) < 2^64), addrVal (by omega : (236) < 2^64)]
    omega
  obtain ⟨s11,F11,H11,Q11,K11⟩ := takeBranch ha H10 (.bCond .CC (188)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .CC _ true B10]
      change s10.setPC (s10.pc + (188)) = _
      rw [H10.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s11 H11
  exact ⟨f,F9 _ _ (F10 _ _ (F11 _ _ (walk))),post⟩

private theorem checkMiddleTo4 (ha : admitted e m a) (he : Entry m a)
    (h0 : 464 ≤ a.size) (test : ¬(a.mid < 236))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p4) vout tail) :
    (W e m a) (.p3) vout (checkMiddle .arm ++ tail) := by
  intro s8 H8 R8_0 R8_1 R8_2 R8_7
  obtain ⟨s9,F9,H9,D9,K9⟩ := putReg
    (shortStep ha H8 5 0 4 (a.bytes+(4)) (by decide) (by decide) rfl
      (by rw [R8_0,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by omega : 4+4 ≤ a.size) hj))) (by decide)
  have R9_5 : get s9 5 = addr (a.mid) := by rw [D9,(he.offsets h0).2]
  obtain ⟨s10,F10,H10,C10,K10⟩ := cmpReg ha H9 (cmpImm 5 236) (by decide) rfl
    (AddWithCarry64 (addr (a.mid)) (~~~(addr (236))) true).2 (by rw [cmpIStep,R9_5] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  have small := u32At_lt m (a.bytes+4)
  rw [(he.offsets h0).2] at small
  have B10 : ConditionHolds .CC s10.pstate = false := by
    rw [C10,condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid) < 2^64), addrVal (by omega : (236) < 2^64)]
    omega
  obtain ⟨s11,F11,H11,Q11,K11⟩ := takeBranch ha H10 (.bCond .CC (188)) (by decide) rfl 11
    (by
      rw [condBranch _ _ .CC _ false B10]
      change s10.setPC (s10.pc + (4)) = _
      rw [H10.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s11 H11
    ((K11 0).trans ((K10 0).trans ((K9 0 (by decide) (by decide)).trans R8_0)))
    ((K11 1).trans ((K10 1).trans ((K9 1 (by decide) (by decide)).trans R8_1)))
    ((K11 2).trans ((K10 2).trans ((K9 2 (by decide) (by decide)).trans R8_2)))
    ((K11 7).trans ((K10 7).trans ((K9 7 (by decide) (by decide)).trans R8_7)))
    ((K11 5).trans ((K10 5).trans R9_5))
  exact ⟨f,F9 _ _ (F10 _ _ (F11 _ _ (walk))),post⟩

private theorem checkResidueTo21 (ha : admitted e m a) (_he : Entry m a)
    (_h0 : a.mid < 2^32) (test : a.mid % 8 ≠ 4)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p4) vout (checkResidue .arm ++ tail) := by
  intro s11 H11 R11_0 R11_1 R11_2 R11_7 R11_5
  obtain ⟨s12,F12,H12,R12_9,K12⟩ := putReg
    (logicalStep ha H11 9 (addr (a.mid % 8)) (by decide) (by decide) (.logicalImm .W64 .AND (r 9) (r 5) 7) rfl
      (by rw [maskStep,R11_5]; exact congrArg (fun w => (put s11 9 w).advancePC) (lowBits a.mid))
      (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s13,F13,H13,C13,K13⟩ := cmpReg ha H12 (cmpImm 9 4) (by decide) rfl
    (AddWithCarry64 (addr (a.mid % 8)) (~~~(addr (4))) true).2 (by rw [cmpIStep,R12_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have B13 : ConditionHolds .NE s13.pstate = true := by
    rw [C13,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid % 8) < 2^64), addrVal (by omega : (4) < 2^64)]
    omega
  obtain ⟨s14,F14,H14,Q14,K14⟩ := takeBranch ha H13 (.bCond .NE (176)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .NE _ true B13]
      change s13.setPC (s13.pc + (176)) = _
      rw [H13.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s14 H14
  exact ⟨f,F12 _ _ (F13 _ _ (F14 _ _ (walk))),post⟩

private theorem checkResidueTo5 (ha : admitted e m a) (_he : Entry m a)
    (_h0 : a.mid < 2^32) (test : ¬(a.mid % 8 ≠ 4))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p5) vout tail) :
    (W e m a) (.p4) vout (checkResidue .arm ++ tail) := by
  intro s11 H11 R11_0 R11_1 R11_2 R11_7 R11_5
  obtain ⟨s12,F12,H12,R12_9,K12⟩ := putReg
    (logicalStep ha H11 9 (addr (a.mid % 8)) (by decide) (by decide) (.logicalImm .W64 .AND (r 9) (r 5) 7) rfl
      (by rw [maskStep,R11_5]; exact congrArg (fun w => (put s11 9 w).advancePC) (lowBits a.mid))
      (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s13,F13,H13,C13,K13⟩ := cmpReg ha H12 (cmpImm 9 4) (by decide) rfl
    (AddWithCarry64 (addr (a.mid % 8)) (~~~(addr (4))) true).2 (by rw [cmpIStep,R12_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have B13 : ConditionHolds .NE s13.pstate = false := by
    rw [C13,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid % 8) < 2^64), addrVal (by omega : (4) < 2^64)]
    omega
  obtain ⟨s14,F14,H14,Q14,K14⟩ := takeBranch ha H13 (.bCond .NE (176)) (by decide) rfl 14
    (by
      rw [condBranch _ _ .NE _ false B13]
      change s13.setPC (s13.pc + (4)) = _
      rw [H13.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s14 H14
    ((K14 0).trans ((K13 0).trans ((K12 0 (by decide) (by decide)).trans R11_0)))
    ((K14 1).trans ((K13 1).trans ((K12 1 (by decide) (by decide)).trans R11_1)))
    ((K14 2).trans ((K13 2).trans ((K12 2 (by decide) (by decide)).trans R11_2)))
    ((K14 7).trans ((K13 7).trans ((K12 7 (by decide) (by decide)).trans R11_7)))
    ((K14 5).trans ((K13 5).trans ((K12 5 (by decide) (by decide)).trans R11_5)))
  exact ⟨f,F12 _ _ (F13 _ _ (F14 _ _ (walk))),post⟩

private theorem checkEndTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : a.mid < 2^32) (test : a.size < a.mid+228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p5) vout (checkEnd .arm ++ tail) := by
  intro s14 H14 R14_0 R14_1 R14_2 R14_7 R14_5
  obtain ⟨s15,F15,H15,R15_6,K15⟩ := putReg
    (logicalStep ha H14 6 (addr (a.mid+(228))) (by decide) (by decide) (immOp .ADD 6 5 228) rfl
      (by rw [incStep,R14_5,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl) (by decide)
  have A15_7 := ((K15 7 (by decide) (by decide)).trans R14_7)
  obtain ⟨s16,F16,H16,C16,K16⟩ := cmpReg ha H15 (regOp .SUBS .xzr (r 6) (r 7)) (by decide) rfl
    (AddWithCarry64 (addr (a.mid+(228))) (~~~(addr (a.size))) true).2 (by rw [cmpStep,R15_6,A15_7] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have small := he.small
  have B16 : ConditionHolds .HI s16.pstate = true := by
    rw [C16,condHI]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid+(228)) < 2^64), addrVal (by omega : (a.size) < 2^64)]
    omega
  obtain ⟨s17,F17,H17,Q17,K17⟩ := takeBranch ha H16 (.bCond .HI (164)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .HI _ true B16]
      change s16.setPC (s16.pc + (164)) = _
      rw [H16.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s17 H17
  exact ⟨f,F15 _ _ (F16 _ _ (F17 _ _ (walk))),post⟩

private theorem checkEndTo6 (ha : admitted e m a) (he : Entry m a)
    (h0 : a.mid < 2^32) (test : ¬(a.size < a.mid+228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p6) vout tail) :
    (W e m a) (.p5) vout (checkEnd .arm ++ tail) := by
  intro s14 H14 R14_0 R14_1 R14_2 R14_7 R14_5
  obtain ⟨s15,F15,H15,R15_6,K15⟩ := putReg
    (logicalStep ha H14 6 (addr (a.mid+(228))) (by decide) (by decide) (immOp .ADD 6 5 228) rfl
      (by rw [incStep,R14_5,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) rfl rfl) (by decide)
  have A15_7 := ((K15 7 (by decide) (by decide)).trans R14_7)
  obtain ⟨s16,F16,H16,C16,K16⟩ := cmpReg ha H15 (regOp .SUBS .xzr (r 6) (r 7)) (by decide) rfl
    (AddWithCarry64 (addr (a.mid+(228))) (~~~(addr (a.size))) true).2 (by rw [cmpStep,R15_6,A15_7] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have small := he.small
  have B16 : ConditionHolds .HI s16.pstate = false := by
    rw [C16,condHI]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.mid+(228)) < 2^64), addrVal (by omega : (a.size) < 2^64)]
    omega
  obtain ⟨s17,F17,H17,Q17,K17⟩ := takeBranch ha H16 (.bCond .HI (164)) (by decide) rfl 17
    (by
      rw [condBranch _ _ .HI _ false B16]
      change s16.setPC (s16.pc + (4)) = _
      rw [H16.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s17 H17
    ((K17 0).trans ((K16 0).trans ((K15 0 (by decide) (by decide)).trans R14_0)))
    ((K17 1).trans ((K16 1).trans ((K15 1 (by decide) (by decide)).trans R14_1)))
    ((K17 2).trans ((K16 2).trans ((K15 2 (by decide) (by decide)).trans R14_2)))
    ((K17 7).trans ((K16 7).trans ((K15 7 (by decide) (by decide)).trans R14_7)))
    ((K17 5).trans ((K16 5).trans ((K15 5 (by decide) (by decide)).trans R14_5)))
    ((K17 6).trans ((K16 6).trans R15_6))
  exact ⟨f,F15 _ _ (F16 _ _ (F17 _ _ (walk))),post⟩

private theorem checkInnerTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : a.inside1 ≠ 228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p6) vout (checkInner .arm ++ tail) := by
  intro s17 H17 R17_0 R17_1 R17_2 R17_7 R17_5 R17_6
  obtain ⟨s18,F18,H18,D18,K18⟩ := putReg
    (shortStep ha H17 9 0 8 (a.bytes+(8)) (by decide) (by decide) rfl
      (by rw [R17_0,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by unfold outer at h0;omega : 8+4 ≤ a.size) hj))) (by decide)
  have R18_9 : get s18 9 = addr (a.inside1) := by rw [D18,(he.inner h0).1]
  obtain ⟨s19,F19,H19,C19,K19⟩ := cmpReg ha H18 (cmpImm 9 228) (by decide) rfl
    (AddWithCarry64 (addr (a.inside1)) (~~~(addr (228))) true).2 (by rw [cmpIStep,R18_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have small := u32At_lt m (a.bytes+8)
  rw [(he.inner h0).1] at small
  have B19 : ConditionHolds .NE s19.pstate = true := by
    rw [C19,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside1) < 2^64), addrVal (by omega : (228) < 2^64)]
    omega
  obtain ⟨s20,F20,H20,Q20,K20⟩ := takeBranch ha H19 (.bCond .NE (152)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .NE _ true B19]
      change s19.setPC (s19.pc + (152)) = _
      rw [H19.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s20 H20
  exact ⟨f,F18 _ _ (F19 _ _ (F20 _ _ (walk))),post⟩

private theorem checkInnerTo7 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : ¬(a.inside1 ≠ 228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p7) vout tail) :
    (W e m a) (.p6) vout (checkInner .arm ++ tail) := by
  intro s17 H17 R17_0 R17_1 R17_2 R17_7 R17_5 R17_6
  obtain ⟨s18,F18,H18,D18,K18⟩ := putReg
    (shortStep ha H17 9 0 8 (a.bytes+(8)) (by decide) (by decide) rfl
      (by rw [R17_0,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by unfold outer at h0;omega : 8+4 ≤ a.size) hj))) (by decide)
  have R18_9 : get s18 9 = addr (a.inside1) := by rw [D18,(he.inner h0).1]
  obtain ⟨s19,F19,H19,C19,K19⟩ := cmpReg ha H18 (cmpImm 9 228) (by decide) rfl
    (AddWithCarry64 (addr (a.inside1)) (~~~(addr (228))) true).2 (by rw [cmpIStep,R18_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩)
  have small := u32At_lt m (a.bytes+8)
  rw [(he.inner h0).1] at small
  have B19 : ConditionHolds .NE s19.pstate = false := by
    rw [C19,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside1) < 2^64), addrVal (by omega : (228) < 2^64)]
    omega
  obtain ⟨s20,F20,H20,Q20,K20⟩ := takeBranch ha H19 (.bCond .NE (152)) (by decide) rfl 20
    (by
      rw [condBranch _ _ .NE _ false B19]
      change s19.setPC (s19.pc + (4)) = _
      rw [H19.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s20 H20
    ((K20 0).trans ((K19 0).trans ((K18 0 (by decide) (by decide)).trans R17_0)))
    ((K20 1).trans ((K19 1).trans ((K18 1 (by decide) (by decide)).trans R17_1)))
    ((K20 2).trans ((K19 2).trans ((K18 2 (by decide) (by decide)).trans R17_2)))
    ((K20 7).trans ((K19 7).trans ((K18 7 (by decide) (by decide)).trans R17_7)))
    ((K20 5).trans ((K19 5).trans ((K18 5 (by decide) (by decide)).trans R17_5)))
    ((K20 6).trans ((K19 6).trans ((K18 6 (by decide) (by decide)).trans R17_6)))
  exact ⟨f,F18 _ _ (F19 _ _ (F20 _ _ (walk))),post⟩

private theorem checkSecondTo21 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : a.inside2 ≠ 228)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p7) vout (checkSecond a .arm ++ tail) := by
  intro s20 H20 R20_0 R20_1 R20_2 R20_7 R20_5 R20_6
  obtain ⟨s21,F21,H21,R21_9,K21⟩ := putReg
    (logicalStep ha H20 9 (addr (a.bytes+(a.mid))) (by decide) (by decide) (regOp .ADD (r 9) (r 0) (r 5)) rfl
      (by rw [addRegStep,R20_0,R20_5,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s22,F22,H22,D22,K22⟩ := putReg
    (shortStep ha H21 9 9 0 (a.bytes+(a.mid)) (by decide) (by decide) rfl
      (by rw [R21_9,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by unfold outer at h0;omega : a.mid+4 ≤ a.size) hj))) (by decide)
  have R22_9 : get s22 9 = addr (a.inside2) := by rw [D22,(he.inner h0).2]
  obtain ⟨s23,F23,H23,C23,K23⟩ := cmpReg ha H22 (cmpImm 9 228) (by decide) rfl
    (AddWithCarry64 (addr (a.inside2)) (~~~(addr (228))) true).2 (by rw [cmpIStep,R22_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  have small := u32At_lt m (a.bytes+a.mid)
  rw [(he.inner h0).2] at small
  have B23 : ConditionHolds .NE s23.pstate = true := by
    rw [C23,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside2) < 2^64), addrVal (by omega : (228) < 2^64)]
    omega
  obtain ⟨s24,F24,H24,Q24,K24⟩ := takeBranch ha H23 (.bCond .NE (136)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .NE _ true B23]
      change s23.setPC (s23.pc + (136)) = _
      rw [H23.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s24 H24
  exact ⟨f,F21 _ _ (F22 _ _ (F23 _ _ (F24 _ _ (walk)))),post⟩

private theorem checkSecondTo8 (ha : admitted e m a) (he : Entry m a)
    (h0 : outer a) (test : ¬(a.inside2 ≠ 228))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p8) vout tail) :
    (W e m a) (.p7) vout (checkSecond a .arm ++ tail) := by
  intro s20 H20 R20_0 R20_1 R20_2 R20_7 R20_5 R20_6
  obtain ⟨s21,F21,H21,R21_9,K21⟩ := putReg
    (logicalStep ha H20 9 (addr (a.bytes+(a.mid))) (by decide) (by decide) (regOp .ADD (r 9) (r 0) (r 5)) rfl
      (by rw [addRegStep,R20_0,R20_5,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s22,F22,H22,D22,K22⟩ := putReg
    (shortStep ha H21 9 9 0 (a.bytes+(a.mid)) (by decide) (by decide) rfl
      (by rw [R21_9,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by unfold outer at h0;omega : a.mid+4 ≤ a.size) hj))) (by decide)
  have R22_9 : get s22 9 = addr (a.inside2) := by rw [D22,(he.inner h0).2]
  obtain ⟨s23,F23,H23,C23,K23⟩ := cmpReg ha H22 (cmpImm 9 228) (by decide) rfl
    (AddWithCarry64 (addr (a.inside2)) (~~~(addr (228))) true).2 (by rw [cmpIStep,R22_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩)
  have small := u32At_lt m (a.bytes+a.mid)
  rw [(he.inner h0).2] at small
  have B23 : ConditionHolds .NE s23.pstate = false := by
    rw [C23,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (a.inside2) < 2^64), addrVal (by omega : (228) < 2^64)]
    omega
  obtain ⟨s24,F24,H24,Q24,K24⟩ := takeBranch ha H23 (.bCond .NE (136)) (by decide) rfl 24
    (by
      rw [condBranch _ _ .NE _ false B23]
      change s23.setPC (s23.pc + (4)) = _
      rw [H23.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s24 H24
    ((K24 0).trans ((K23 0).trans ((K22 0 (by decide) (by decide)).trans ((K21 0 (by decide) (by decide)).trans R20_0))))
    ((K24 1).trans ((K23 1).trans ((K22 1 (by decide) (by decide)).trans ((K21 1 (by decide) (by decide)).trans R20_1))))
    ((K24 2).trans ((K23 2).trans ((K22 2 (by decide) (by decide)).trans ((K21 2 (by decide) (by decide)).trans R20_2))))
    ((K24 7).trans ((K23 7).trans ((K22 7 (by decide) (by decide)).trans ((K21 7 (by decide) (by decide)).trans R20_7))))
    ((K24 5).trans ((K23 5).trans ((K22 5 (by decide) (by decide)).trans ((K21 5 (by decide) (by decide)).trans R20_5))))
    ((K24 6).trans ((K23 6).trans ((K22 6 (by decide) (by decide)).trans ((K21 6 (by decide) (by decide)).trans R20_6))))
  exact ⟨f,F21 _ _ (F22 _ _ (F23 _ _ (F24 _ _ (walk)))),post⟩

private theorem setStartTo9 (ha : admitted e m a) (he : Entry m a)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 236 (a.mid+228)) vout tail) :
    (W e m a) (.p8) vout (setStart .arm ++ tail) := by
  intro s24 H24 R24_0 R24_1 R24_2 R24_7 R24_5 R24_6
  obtain ⟨s25,F25,H25,R25_4,K25⟩ := putReg
    (logicalStep ha H24 4 (addr (236)) (by decide) (by decide) (movZ 4 236) rfl
      (movZStep _ _ _ _)
      (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) rfl rfl) (by decide)
  have A25_1 := ((K25 1 (by decide) (by decide)).trans R24_1)
  obtain ⟨s26,F26,H26,D26,K26⟩ := putReg
    (readStep ha H25 8 1 8 (a.lengths+(8)) (by decide) (by decide) rfl
      (by rw [A25_1,addrSum] <;> rfl)
      (fun _ hj => Or.inr (Or.inl (withinRead he.lengthsFit (by omega : 8+8 ≤ 16) hj)))) (by decide)
  have R26_8 : get s26 8 = addr (used a.draft) := by rw [D26,he.usedEq]
  obtain ⟨f,walk,post⟩ := rest s26 H26
    ((K26 0 (by decide) (by decide)).trans ((K25 0 (by decide) (by decide)).trans R24_0))
    ((K26 2 (by decide) (by decide)).trans ((K25 2 (by decide) (by decide)).trans R24_2))
    ((K26 7 (by decide) (by decide)).trans ((K25 7 (by decide) (by decide)).trans R24_7))
    ((K26 5 (by decide) (by decide)).trans ((K25 5 (by decide) (by decide)).trans R24_5))
    R26_8
    ((K26 4 (by decide) (by decide)).trans R25_4)
    ((K26 6 (by decide) (by decide)).trans ((K25 6 (by decide) (by decide)).trans R24_6))
  exact ⟨f,F25 _ _ (F26 _ _ (walk)),post⟩

private theorem leftEndTo21 (ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    (_h0 : 464 ≤ a.size) (h1 : a.mid < 2^32) (h2 : i < 2^64) (test : a.mid ≤ i)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p9 i j) vout (leftEnd .arm ++ tail) := by
  intro s26 H26 R26_0 R26_2 R26_7 R26_5 R26_8 R26_4 R26_6
  obtain ⟨s27,F27,H27,C27,K27⟩ := cmpReg ha H26 (regOp .SUBS .xzr (r 4) (r 5)) (by decide) rfl
    (AddWithCarry64 (addr (i)) (~~~(addr (a.mid))) true).2 (by rw [cmpStep,R26_4,R26_5] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  have B27 : ConditionHolds .CS s27.pstate = true := by
    rw [C27,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (i) < 2^64), addrVal (by omega : (a.mid) < 2^64)]
    omega
  obtain ⟨s28,F28,H28,Q28,K28⟩ := takeBranch ha H27 (.bCond .CS (120)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .CS _ true B27]
      change s27.setPC (s27.pc + (120)) = _
      rw [H27.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s28 H28
  exact ⟨f,F27 _ _ (F28 _ _ (walk)),post⟩

private theorem leftEndTo10 (ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    (_h0 : 464 ≤ a.size) (h1 : a.mid < 2^32) (h2 : i < 2^64) (test : ¬(a.mid ≤ i))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p10 i j) vout tail) :
    (W e m a) (.p9 i j) vout (leftEnd .arm ++ tail) := by
  intro s26 H26 R26_0 R26_2 R26_7 R26_5 R26_8 R26_4 R26_6
  obtain ⟨s27,F27,H27,C27,K27⟩ := cmpReg ha H26 (regOp .SUBS .xzr (r 4) (r 5)) (by decide) rfl
    (AddWithCarry64 (addr (i)) (~~~(addr (a.mid))) true).2 (by rw [cmpStep,R26_4,R26_5] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩)
  have B27 : ConditionHolds .CS s27.pstate = false := by
    rw [C27,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (i) < 2^64), addrVal (by omega : (a.mid) < 2^64)]
    omega
  obtain ⟨s28,F28,H28,Q28,K28⟩ := takeBranch ha H27 (.bCond .CS (120)) (by decide) rfl 28
    (by
      rw [condBranch _ _ .CS _ false B27]
      change s27.setPC (s27.pc + (4)) = _
      rw [H27.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s28 H28
    ((K28 0).trans ((K27 0).trans R26_0))
    ((K28 2).trans ((K27 2).trans R26_2))
    ((K28 7).trans ((K27 7).trans R26_7))
    ((K28 5).trans ((K27 5).trans R26_5))
    ((K28 8).trans ((K27 8).trans R26_8))
    ((K28 4).trans ((K27 4).trans R26_4))
    ((K28 6).trans ((K27 6).trans R26_6))
  exact ⟨f,F27 _ _ (F28 _ _ (walk)),post⟩

private theorem rightEndTo21 (ha : admitted e m a) (he : Entry m a) {i j : Nat}
    (h0 : j < 2^64) (test : a.size ≤ j)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p21) vout tail) :
    (W e m a) (.p10 i j) vout (rightEnd .arm ++ tail) := by
  intro s28 H28 R28_0 R28_2 R28_7 R28_5 R28_8 R28_4 R28_6
  obtain ⟨s29,F29,H29,C29,K29⟩ := cmpReg ha H28 (regOp .SUBS .xzr (r 6) (r 7)) (by decide) rfl
    (AddWithCarry64 (addr (j)) (~~~(addr (a.size))) true).2 (by rw [cmpStep,R28_6,R28_7] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have small := he.small
  have B29 : ConditionHolds .CS s29.pstate = true := by
    rw [C29,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (j) < 2^64), addrVal (by omega : (a.size) < 2^64)]
    omega
  obtain ⟨s30,F30,H30,Q30,K30⟩ := takeBranch ha H29 (.bCond .CS (112)) (by decide) rfl 57
    (by
      rw [condBranch _ _ .CS _ true B29]
      change s29.setPC (s29.pc + (112)) = _
      rw [H29.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s30 H30
  exact ⟨f,F29 _ _ (F30 _ _ (walk)),post⟩

private theorem rightEndTo11 (ha : admitted e m a) (he : Entry m a) {i j : Nat}
    (h0 : j < 2^64) (test : ¬(a.size ≤ j))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p11 i j) vout tail) :
    (W e m a) (.p10 i j) vout (rightEnd .arm ++ tail) := by
  intro s28 H28 R28_0 R28_2 R28_7 R28_5 R28_8 R28_4 R28_6
  obtain ⟨s29,F29,H29,C29,K29⟩ := cmpReg ha H28 (regOp .SUBS .xzr (r 6) (r 7)) (by decide) rfl
    (AddWithCarry64 (addr (j)) (~~~(addr (a.size))) true).2 (by rw [cmpStep,R28_6,R28_7] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have small := he.small
  have B29 : ConditionHolds .CS s29.pstate = false := by
    rw [C29,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (j) < 2^64), addrVal (by omega : (a.size) < 2^64)]
    omega
  obtain ⟨s30,F30,H30,Q30,K30⟩ := takeBranch ha H29 (.bCond .CS (112)) (by decide) rfl 30
    (by
      rw [condBranch _ _ .CS _ false B29]
      change s29.setPC (s29.pc + (4)) = _
      rw [H29.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s30 H30
    ((K30 0).trans ((K29 0).trans R28_0))
    ((K30 2).trans ((K29 2).trans R28_2))
    ((K30 7).trans ((K29 7).trans R28_7))
    ((K30 5).trans ((K29 5).trans R28_5))
    ((K30 8).trans ((K29 8).trans R28_8))
    ((K30 4).trans ((K29 4).trans R28_4))
    ((K30 6).trans ((K29 6).trans R28_6))
  exact ⟨f,F29 _ _ (F30 _ _ (walk)),post⟩

private theorem loadPairTo19 (ha : admitted e m a) (he : Entry m a) {i j x y : Nat}
    (h0 : i+8 ≤ a.size) (h1 : j+8 ≤ a.size) (_h2 : i % 8 = 4) (_h3 : j % 8 = 0) (h4 : u64At m (a.bytes+i) = x) (h5 : u64At m (a.bytes+j) = y) (test : x < y)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p19 i j) vout tail) :
    (W e m a) (.p11 i j) vout (loadPair i j .arm ++ tail) := by
  intro s30 H30 R30_0 R30_2 R30_7 R30_5 R30_8 R30_4 R30_6
  obtain ⟨s31,F31,H31,R31_9,K31⟩ := putReg
    (logicalStep ha H30 9 (addr (a.bytes+(i))) (by decide) (by decide) (regOp .ADD (r 9) (r 0) (r 4)) rfl
      (by rw [addRegStep,R30_0,R30_4,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s32,F32,H32,D32,K32⟩ := putReg
    (readStep ha H31 9 9 0 (a.bytes+(i)) (by decide) (by decide) rfl
      (by rw [R31_9,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by omega : i+8 ≤ a.size) hj))) (by decide)
  have R32_9 : get s32 9 = addr (x) := by rw [D32,h4]
  have A32_0 := ((K32 0 (by decide) (by decide)).trans ((K31 0 (by decide) (by decide)).trans R30_0))
  have A32_6 := ((K32 6 (by decide) (by decide)).trans ((K31 6 (by decide) (by decide)).trans R30_6))
  obtain ⟨s33,F33,H33,R33_10,K33⟩ := putReg
    (logicalStep ha H32 10 (addr (a.bytes+(j))) (by decide) (by decide) (regOp .ADD (r 10) (r 0) (r 6)) rfl
      (by rw [addRegStep,A32_0,A32_6,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s34,F34,H34,D34,K34⟩ := putReg
    (readStep ha H33 10 10 0 (a.bytes+(j)) (by decide) (by decide) rfl
      (by rw [R33_10,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by omega : j+8 ≤ a.size) hj))) (by decide)
  have R34_10 : get s34 10 = addr (y) := by rw [D34,h5]
  have A34_9 := ((K34 9 (by decide) (by decide)).trans ((K33 9 (by decide) (by decide)).trans R32_9))
  obtain ⟨s35,F35,H35,C35,K35⟩ := cmpReg ha H34 (regOp .SUBS .xzr (r 9) (r 10)) (by decide) rfl
    (AddWithCarry64 (addr (x)) (~~~(addr (y))) true).2 (by rw [cmpStep,A34_9,R34_10] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have sx := SeenSize.u64At_lt m (a.bytes+i)
  have sy := SeenSize.u64At_lt m (a.bytes+j)
  rw [h4] at sx
  rw [h5] at sy
  have B35 : ConditionHolds .CC s35.pstate = true := by
    rw [C35,condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)]
    omega
  obtain ⟨s36,F36,H36,Q36,K36⟩ := takeBranch ha H35 (.bCond .CC (72)) (by decide) rfl 53
    (by
      rw [condBranch _ _ .CC _ true B35]
      change s35.setPC (s35.pc + (72)) = _
      rw [H35.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s36 H36
    ((K36 0).trans ((K35 0).trans ((K34 0 (by decide) (by decide)).trans ((K33 0 (by decide) (by decide)).trans ((K32 0 (by decide) (by decide)).trans ((K31 0 (by decide) (by decide)).trans R30_0))))))
    ((K36 2).trans ((K35 2).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans ((K32 2 (by decide) (by decide)).trans ((K31 2 (by decide) (by decide)).trans R30_2))))))
    ((K36 7).trans ((K35 7).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans ((K32 7 (by decide) (by decide)).trans ((K31 7 (by decide) (by decide)).trans R30_7))))))
    ((K36 5).trans ((K35 5).trans ((K34 5 (by decide) (by decide)).trans ((K33 5 (by decide) (by decide)).trans ((K32 5 (by decide) (by decide)).trans ((K31 5 (by decide) (by decide)).trans R30_5))))))
    ((K36 8).trans ((K35 8).trans ((K34 8 (by decide) (by decide)).trans ((K33 8 (by decide) (by decide)).trans ((K32 8 (by decide) (by decide)).trans ((K31 8 (by decide) (by decide)).trans R30_8))))))
    ((K36 4).trans ((K35 4).trans ((K34 4 (by decide) (by decide)).trans ((K33 4 (by decide) (by decide)).trans ((K32 4 (by decide) (by decide)).trans ((K31 4 (by decide) (by decide)).trans R30_4))))))
    ((K36 6).trans ((K35 6).trans ((K34 6 (by decide) (by decide)).trans ((K33 6 (by decide) (by decide)).trans ((K32 6 (by decide) (by decide)).trans ((K31 6 (by decide) (by decide)).trans R30_6))))))
  exact ⟨f,F31 _ _ (F32 _ _ (F33 _ _ (F34 _ _ (F35 _ _ (F36 _ _ (walk)))))),post⟩

private theorem loadPairTo12 (ha : admitted e m a) (he : Entry m a) {i j x y : Nat}
    (h0 : i+8 ≤ a.size) (h1 : j+8 ≤ a.size) (_h2 : i % 8 = 4) (_h3 : j % 8 = 0) (h4 : u64At m (a.bytes+i) = x) (h5 : u64At m (a.bytes+j) = y) (test : ¬(x < y))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p12 i j x y) vout tail) :
    (W e m a) (.p11 i j) vout (loadPair i j .arm ++ tail) := by
  intro s30 H30 R30_0 R30_2 R30_7 R30_5 R30_8 R30_4 R30_6
  obtain ⟨s31,F31,H31,R31_9,K31⟩ := putReg
    (logicalStep ha H30 9 (addr (a.bytes+(i))) (by decide) (by decide) (regOp .ADD (r 9) (r 0) (r 4)) rfl
      (by rw [addRegStep,R30_0,R30_4,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s32,F32,H32,D32,K32⟩ := putReg
    (readStep ha H31 9 9 0 (a.bytes+(i)) (by decide) (by decide) rfl
      (by rw [R31_9,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by omega : i+8 ≤ a.size) hj))) (by decide)
  have R32_9 : get s32 9 = addr (x) := by rw [D32,h4]
  have A32_0 := ((K32 0 (by decide) (by decide)).trans ((K31 0 (by decide) (by decide)).trans R30_0))
  have A32_6 := ((K32 6 (by decide) (by decide)).trans ((K31 6 (by decide) (by decide)).trans R30_6))
  obtain ⟨s33,F33,H33,R33_10,K33⟩ := putReg
    (logicalStep ha H32 10 (addr (a.bytes+(j))) (by decide) (by decide) (regOp .ADD (r 10) (r 0) (r 6)) rfl
      (by rw [addRegStep,A32_0,A32_6,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s34,F34,H34,D34,K34⟩ := putReg
    (readStep ha H33 10 10 0 (a.bytes+(j)) (by decide) (by decide) rfl
      (by rw [R33_10,addrSum] <;> rfl)
      (fun _ hj => Or.inl (withinRead he.bytesFit (by omega : j+8 ≤ a.size) hj))) (by decide)
  have R34_10 : get s34 10 = addr (y) := by rw [D34,h5]
  have A34_9 := ((K34 9 (by decide) (by decide)).trans ((K33 9 (by decide) (by decide)).trans R32_9))
  obtain ⟨s35,F35,H35,C35,K35⟩ := cmpReg ha H34 (regOp .SUBS .xzr (r 9) (r 10)) (by decide) rfl
    (AddWithCarry64 (addr (x)) (~~~(addr (y))) true).2 (by rw [cmpStep,A34_9,R34_10] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩)
  have sx := SeenSize.u64At_lt m (a.bytes+i)
  have sy := SeenSize.u64At_lt m (a.bytes+j)
  rw [h4] at sx
  rw [h5] at sy
  have B35 : ConditionHolds .CC s35.pstate = false := by
    rw [C35,condCC]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)]
    omega
  obtain ⟨s36,F36,H36,Q36,K36⟩ := takeBranch ha H35 (.bCond .CC (72)) (by decide) rfl 36
    (by
      rw [condBranch _ _ .CC _ false B35]
      change s35.setPC (s35.pc + (4)) = _
      rw [H35.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s36 H36
    ((K36 0).trans ((K35 0).trans ((K34 0 (by decide) (by decide)).trans ((K33 0 (by decide) (by decide)).trans ((K32 0 (by decide) (by decide)).trans ((K31 0 (by decide) (by decide)).trans R30_0))))))
    ((K36 2).trans ((K35 2).trans ((K34 2 (by decide) (by decide)).trans ((K33 2 (by decide) (by decide)).trans ((K32 2 (by decide) (by decide)).trans ((K31 2 (by decide) (by decide)).trans R30_2))))))
    ((K36 7).trans ((K35 7).trans ((K34 7 (by decide) (by decide)).trans ((K33 7 (by decide) (by decide)).trans ((K32 7 (by decide) (by decide)).trans ((K31 7 (by decide) (by decide)).trans R30_7))))))
    ((K36 5).trans ((K35 5).trans ((K34 5 (by decide) (by decide)).trans ((K33 5 (by decide) (by decide)).trans ((K32 5 (by decide) (by decide)).trans ((K31 5 (by decide) (by decide)).trans R30_5))))))
    ((K36 8).trans ((K35 8).trans ((K34 8 (by decide) (by decide)).trans ((K33 8 (by decide) (by decide)).trans ((K32 8 (by decide) (by decide)).trans ((K31 8 (by decide) (by decide)).trans R30_8))))))
    ((K36 4).trans ((K35 4).trans ((K34 4 (by decide) (by decide)).trans ((K33 4 (by decide) (by decide)).trans ((K32 4 (by decide) (by decide)).trans ((K31 4 (by decide) (by decide)).trans R30_4))))))
    ((K36 6).trans ((K35 6).trans ((K34 6 (by decide) (by decide)).trans ((K33 6 (by decide) (by decide)).trans ((K32 6 (by decide) (by decide)).trans ((K31 6 (by decide) (by decide)).trans R30_6))))))
    ((K36 9).trans ((K35 9).trans ((K34 9 (by decide) (by decide)).trans ((K33 9 (by decide) (by decide)).trans R32_9)))) (Q36.trans C35)
  exact ⟨f,F31 _ _ (F32 _ _ (F33 _ _ (F34 _ _ (F35 _ _ (F36 _ _ (walk)))))),post⟩

private theorem compareGreaterTo20 (ha : admitted e m a) (_he : Entry m a) {i j x y : Nat}
    (h0 : x < 2^64) (h1 : y < 2^64) (test : y < x)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p20 i j) vout tail) :
    (W e m a) (.p12 i j x y) vout (compareGreater .arm ++ tail) := by
  intro s36 H36 R36_0 R36_2 R36_7 R36_5 R36_8 R36_4 R36_6 R36_9 C
  have B36 : ConditionHolds .HI s36.pstate = true := by
    rw [C,condHI]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)]
    omega
  obtain ⟨s37,F37,H37,Q37,K37⟩ := takeBranch ha H36 (.bCond .HI (76)) (by decide) rfl 55
    (by
      rw [condBranch _ _ .HI _ true B36]
      change s36.setPC (s36.pc + (76)) = _
      rw [H36.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s37 H37
    ((K37 0).trans R36_0)
    ((K37 2).trans R36_2)
    ((K37 7).trans R36_7)
    ((K37 5).trans R36_5)
    ((K37 8).trans R36_8)
    ((K37 4).trans R36_4)
    ((K37 6).trans R36_6)
  exact ⟨f,F37 _ _ (walk),post⟩

private theorem compareGreaterTo13 (ha : admitted e m a) (_he : Entry m a) {i j x y : Nat}
    (h0 : x < 2^64) (h1 : y < 2^64) (test : ¬(y < x))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p13 i j x) vout tail) :
    (W e m a) (.p12 i j x y) vout (compareGreater .arm ++ tail) := by
  intro s36 H36 R36_0 R36_2 R36_7 R36_5 R36_8 R36_4 R36_6 R36_9 C
  have B36 : ConditionHolds .HI s36.pstate = false := by
    rw [C,condHI]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (x) < 2^64), addrVal (by omega : (y) < 2^64)]
    omega
  obtain ⟨s37,F37,H37,Q37,K37⟩ := takeBranch ha H36 (.bCond .HI (76)) (by decide) rfl 37
    (by
      rw [condBranch _ _ .HI _ false B36]
      change s36.setPC (s36.pc + (4)) = _
      rw [H36.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s37 H37
    ((K37 0).trans R36_0)
    ((K37 2).trans R36_2)
    ((K37 7).trans R36_7)
    ((K37 5).trans R36_5)
    ((K37 8).trans R36_8)
    ((K37 4).trans R36_4)
    ((K37 6).trans R36_6)
    ((K37 9).trans R36_9)
  exact ⟨f,F37 _ _ (walk),post⟩

private theorem resetRecordsTo14 (ha : admitted e m a) (_he : Entry m a) {i j x : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p14 i j x 0) vout tail) :
    (W e m a) (.p13 i j x) vout (resetRecords .arm ++ tail) := by
  intro s37 H37 R37_0 R37_2 R37_7 R37_5 R37_8 R37_4 R37_6 R37_9
  obtain ⟨s38,F38,H38,R38_11,K38⟩ := putReg
    (logicalStep ha H37 11 (addr (0)) (by decide) (by decide) (movZ 11 0) rfl
      (movZStep _ _ _ _)
      (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨f,walk,post⟩ := rest s38 H38
    ((K38 0 (by decide) (by decide)).trans R37_0)
    ((K38 2 (by decide) (by decide)).trans R37_2)
    ((K38 7 (by decide) (by decide)).trans R37_7)
    ((K38 5 (by decide) (by decide)).trans R37_5)
    ((K38 8 (by decide) (by decide)).trans R37_8)
    ((K38 4 (by decide) (by decide)).trans R37_4)
    ((K38 6 (by decide) (by decide)).trans R37_6)
    ((K38 9 (by decide) (by decide)).trans R37_9)
    R38_11
  exact ⟨f,F38 _ _ (walk),post⟩

private theorem recordEndTo22 (ha : admitted e m a) (he : Entry m a) {i j x p : Nat} (test : p = used a.draft)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p22) vout tail) :
    (W e m a) (.p14 i j x p) vout (recordEnd .arm ++ tail) := by
  intro s38 H38 R38_0 R38_2 R38_7 R38_5 R38_8 R38_4 R38_6 R38_9 R38_11
  obtain ⟨s39,F39,H39,C39,K39⟩ := cmpReg ha H38 (regOp .SUBS .xzr (r 11) (r 8)) (by decide) rfl
    (AddWithCarry64 (addr (p)) (~~~(addr (used a.draft))) true).2 (by rw [cmpStep,R38_11,R38_8] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  have small := he.draftSmall
  have B39 : ConditionHolds .CS s39.pstate = true := by
    rw [C39,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (p) < 2^64), addrVal (by omega : (used a.draft) < 2^64)]
    omega
  obtain ⟨s40,F40,H40,Q40,K40⟩ := takeBranch ha H39 (.bCond .CS (80)) (by decide) rfl 59
    (by
      rw [condBranch _ _ .CS _ true B39]
      change s39.setPC (s39.pc + (80)) = _
      rw [H39.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s40 H40
  exact ⟨f,F39 _ _ (F40 _ _ (walk)),post⟩

private theorem recordEndTo15 (ha : admitted e m a) (he : Entry m a) {i j x p : Nat} (test : p < used a.draft)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p15 i j x p) vout tail) :
    (W e m a) (.p14 i j x p) vout (recordEnd .arm ++ tail) := by
  intro s38 H38 R38_0 R38_2 R38_7 R38_5 R38_8 R38_4 R38_6 R38_9 R38_11
  obtain ⟨s39,F39,H39,C39,K39⟩ := cmpReg ha H38 (regOp .SUBS .xzr (r 11) (r 8)) (by decide) rfl
    (AddWithCarry64 (addr (p)) (~~~(addr (used a.draft))) true).2 (by rw [cmpStep,R38_11,R38_8] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩)
  have small := he.draftSmall
  have B39 : ConditionHolds .CS s39.pstate = false := by
    rw [C39,condCS]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (p) < 2^64), addrVal (by omega : (used a.draft) < 2^64)]
    omega
  obtain ⟨s40,F40,H40,Q40,K40⟩ := takeBranch ha H39 (.bCond .CS (80)) (by decide) rfl 40
    (by
      rw [condBranch _ _ .CS _ false B39]
      change s39.setPC (s39.pc + (4)) = _
      rw [H39.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s40 H40
    ((K40 0).trans ((K39 0).trans R38_0))
    ((K40 2).trans ((K39 2).trans R38_2))
    ((K40 7).trans ((K39 7).trans R38_7))
    ((K40 5).trans ((K39 5).trans R38_5))
    ((K40 8).trans ((K39 8).trans R38_8))
    ((K40 4).trans ((K39 4).trans R38_4))
    ((K40 6).trans ((K39 6).trans R38_6))
    ((K40 9).trans ((K39 9).trans R38_9))
    ((K40 11).trans ((K39 11).trans R38_11))
  exact ⟨f,F39 _ _ (F40 _ _ (walk)),post⟩

private theorem loadTopicTo17 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+8 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p) = v) (test : v ≠ 5)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p17 i j x p) vout tail) :
    (W e m a) (.p15 i j x p) vout (loadTopic p .arm ++ tail) := by
  intro s40 H40 R40_0 R40_2 R40_7 R40_5 R40_8 R40_4 R40_6 R40_9 R40_11
  obtain ⟨s41,F41,H41,R41_12,K41⟩ := putReg
    (logicalStep ha H40 12 (addr (a.records+(p))) (by decide) (by decide) (regOp .ADD (r 12) (r 2) (r 11)) rfl
      (by rw [addRegStep,R40_2,R40_11,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s42,F42,H42,D42,K42⟩ := putReg
    (readStep ha H41 13 12 0 (a.records+(p)) (by decide) (by decide) rfl
      (by rw [R41_12,addrSum] <;> rfl)
      (fun _ hj => Or.inr (Or.inr (withinRead he.recordsFit (by omega : p+8 ≤ used a.draft) hj)))) (by decide)
  have R42_13 : get s42 13 = addr (v) := by rw [D42,h2]
  obtain ⟨s43,F43,H43,C43,K43⟩ := cmpReg ha H42 (cmpImm 13 5) (by decide) rfl
    (AddWithCarry64 (addr (v)) (~~~(addr (5))) true).2 (by rw [cmpIStep,R42_13] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
  have small := SeenSize.u64At_lt m (a.records+p)
  rw [h2] at small
  have B43 : ConditionHolds .NE s43.pstate = true := by
    rw [C43,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (5) < 2^64)]
    omega
  obtain ⟨s44,F44,H44,Q44,K44⟩ := takeBranch ha H43 (.bCond .NE (16)) (by decide) rfl 47
    (by
      rw [condBranch _ _ .NE _ true B43]
      change s43.setPC (s43.pc + (16)) = _
      rw [H43.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s44 H44
    ((K44 0).trans ((K43 0).trans ((K42 0 (by decide) (by decide)).trans ((K41 0 (by decide) (by decide)).trans R40_0))))
    ((K44 2).trans ((K43 2).trans ((K42 2 (by decide) (by decide)).trans ((K41 2 (by decide) (by decide)).trans R40_2))))
    ((K44 7).trans ((K43 7).trans ((K42 7 (by decide) (by decide)).trans ((K41 7 (by decide) (by decide)).trans R40_7))))
    ((K44 5).trans ((K43 5).trans ((K42 5 (by decide) (by decide)).trans ((K41 5 (by decide) (by decide)).trans R40_5))))
    ((K44 8).trans ((K43 8).trans ((K42 8 (by decide) (by decide)).trans ((K41 8 (by decide) (by decide)).trans R40_8))))
    ((K44 4).trans ((K43 4).trans ((K42 4 (by decide) (by decide)).trans ((K41 4 (by decide) (by decide)).trans R40_4))))
    ((K44 6).trans ((K43 6).trans ((K42 6 (by decide) (by decide)).trans ((K41 6 (by decide) (by decide)).trans R40_6))))
    ((K44 9).trans ((K43 9).trans ((K42 9 (by decide) (by decide)).trans ((K41 9 (by decide) (by decide)).trans R40_9))))
    ((K44 11).trans ((K43 11).trans ((K42 11 (by decide) (by decide)).trans ((K41 11 (by decide) (by decide)).trans R40_11))))
    ((K44 12).trans ((K43 12).trans ((K42 12 (by decide) (by decide)).trans R41_12)))
  exact ⟨f,F41 _ _ (F42 _ _ (F43 _ _ (F44 _ _ (walk)))),post⟩

private theorem loadTopicTo16 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+8 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p) = v) (test : ¬(v ≠ 5))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p16 i j x p) vout tail) :
    (W e m a) (.p15 i j x p) vout (loadTopic p .arm ++ tail) := by
  intro s40 H40 R40_0 R40_2 R40_7 R40_5 R40_8 R40_4 R40_6 R40_9 R40_11
  obtain ⟨s41,F41,H41,R41_12,K41⟩ := putReg
    (logicalStep ha H40 12 (addr (a.records+(p))) (by decide) (by decide) (regOp .ADD (r 12) (r 2) (r 11)) rfl
      (by rw [addRegStep,R40_2,R40_11,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s42,F42,H42,D42,K42⟩ := putReg
    (readStep ha H41 13 12 0 (a.records+(p)) (by decide) (by decide) rfl
      (by rw [R41_12,addrSum] <;> rfl)
      (fun _ hj => Or.inr (Or.inr (withinRead he.recordsFit (by omega : p+8 ≤ used a.draft) hj)))) (by decide)
  have R42_13 : get s42 13 = addr (v) := by rw [D42,h2]
  obtain ⟨s43,F43,H43,C43,K43⟩ := cmpReg ha H42 (cmpImm 13 5) (by decide) rfl
    (AddWithCarry64 (addr (v)) (~~~(addr (5))) true).2 (by rw [cmpIStep,R42_13] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩)
  have small := SeenSize.u64At_lt m (a.records+p)
  rw [h2] at small
  have B43 : ConditionHolds .NE s43.pstate = false := by
    rw [C43,condNE]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (5) < 2^64)]
    omega
  obtain ⟨s44,F44,H44,Q44,K44⟩ := takeBranch ha H43 (.bCond .NE (16)) (by decide) rfl 44
    (by
      rw [condBranch _ _ .NE _ false B43]
      change s43.setPC (s43.pc + (4)) = _
      rw [H43.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s44 H44
    ((K44 0).trans ((K43 0).trans ((K42 0 (by decide) (by decide)).trans ((K41 0 (by decide) (by decide)).trans R40_0))))
    ((K44 2).trans ((K43 2).trans ((K42 2 (by decide) (by decide)).trans ((K41 2 (by decide) (by decide)).trans R40_2))))
    ((K44 7).trans ((K43 7).trans ((K42 7 (by decide) (by decide)).trans ((K41 7 (by decide) (by decide)).trans R40_7))))
    ((K44 5).trans ((K43 5).trans ((K42 5 (by decide) (by decide)).trans ((K41 5 (by decide) (by decide)).trans R40_5))))
    ((K44 8).trans ((K43 8).trans ((K42 8 (by decide) (by decide)).trans ((K41 8 (by decide) (by decide)).trans R40_8))))
    ((K44 4).trans ((K43 4).trans ((K42 4 (by decide) (by decide)).trans ((K41 4 (by decide) (by decide)).trans R40_4))))
    ((K44 6).trans ((K43 6).trans ((K42 6 (by decide) (by decide)).trans ((K41 6 (by decide) (by decide)).trans R40_6))))
    ((K44 9).trans ((K43 9).trans ((K42 9 (by decide) (by decide)).trans ((K41 9 (by decide) (by decide)).trans R40_9))))
    ((K44 11).trans ((K43 11).trans ((K42 11 (by decide) (by decide)).trans ((K41 11 (by decide) (by decide)).trans R40_11))))
    ((K44 12).trans ((K43 12).trans ((K42 12 (by decide) (by decide)).trans R41_12)))
  exact ⟨f,F41 _ _ (F42 _ _ (F43 _ _ (F44 _ _ (walk)))),post⟩

private theorem readProposerTo18 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+32 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p+24) = v) (h3 : x < 2^64) (test : v = x)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p18 i j) vout tail) :
    (W e m a) (.p16 i j x p) vout (readProposer p .arm ++ tail) := by
  intro s44 H44 R44_0 R44_2 R44_7 R44_5 R44_8 R44_4 R44_6 R44_9 R44_11 R44_12
  obtain ⟨s45,F45,H45,D45,K45⟩ := putReg
    (readStep ha H44 13 12 24 (a.records+(p+24)) (by decide) (by decide) rfl
      (by rw [R44_12,addrSum];rw [Nat.add_assoc])
      (fun _ hj => Or.inr (Or.inr (withinRead he.recordsFit (by omega : p+24+8 ≤ used a.draft) hj)))) (by decide)
  have R45_13 : get s45 13 = addr (v) := by rw [D45,← Nat.add_assoc,h2]
  have A45_9 := ((K45 9 (by decide) (by decide)).trans R44_9)
  obtain ⟨s46,F46,H46,C46,K46⟩ := cmpReg ha H45 (regOp .SUBS .xzr (r 13) (r 9)) (by decide) rfl
    (AddWithCarry64 (addr (v)) (~~~(addr (x))) true).2 (by rw [cmpStep,R45_13,A45_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
  have small := SeenSize.u64At_lt m (a.records+p+24)
  rw [h2] at small
  have B46 : ConditionHolds .EQ s46.pstate = true := by
    rw [C46,condEQ]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (x) < 2^64)]
    omega
  obtain ⟨s47,F47,H47,Q47,K47⟩ := takeBranch ha H46 (.bCond .EQ (24)) (by decide) rfl 52
    (by
      rw [condBranch _ _ .EQ _ true B46]
      change s46.setPC (s46.pc + (24)) = _
      rw [H46.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s47 H47
    ((K47 0).trans ((K46 0).trans ((K45 0 (by decide) (by decide)).trans R44_0)))
    ((K47 2).trans ((K46 2).trans ((K45 2 (by decide) (by decide)).trans R44_2)))
    ((K47 7).trans ((K46 7).trans ((K45 7 (by decide) (by decide)).trans R44_7)))
    ((K47 5).trans ((K46 5).trans ((K45 5 (by decide) (by decide)).trans R44_5)))
    ((K47 8).trans ((K46 8).trans ((K45 8 (by decide) (by decide)).trans R44_8)))
    ((K47 4).trans ((K46 4).trans ((K45 4 (by decide) (by decide)).trans R44_4)))
    ((K47 6).trans ((K46 6).trans ((K45 6 (by decide) (by decide)).trans R44_6)))
  exact ⟨f,F45 _ _ (F46 _ _ (F47 _ _ (walk))),post⟩

private theorem readProposerTo17 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+32 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p+24) = v) (h3 : x < 2^64) (test : ¬(v = x))
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p17 i j x p) vout tail) :
    (W e m a) (.p16 i j x p) vout (readProposer p .arm ++ tail) := by
  intro s44 H44 R44_0 R44_2 R44_7 R44_5 R44_8 R44_4 R44_6 R44_9 R44_11 R44_12
  obtain ⟨s45,F45,H45,D45,K45⟩ := putReg
    (readStep ha H44 13 12 24 (a.records+(p+24)) (by decide) (by decide) rfl
      (by rw [R44_12,addrSum];rw [Nat.add_assoc])
      (fun _ hj => Or.inr (Or.inr (withinRead he.recordsFit (by omega : p+24+8 ≤ used a.draft) hj)))) (by decide)
  have R45_13 : get s45 13 = addr (v) := by rw [D45,← Nat.add_assoc,h2]
  have A45_9 := ((K45 9 (by decide) (by decide)).trans R44_9)
  obtain ⟨s46,F46,H46,C46,K46⟩ := cmpReg ha H45 (regOp .SUBS .xzr (r 13) (r 9)) (by decide) rfl
    (AddWithCarry64 (addr (v)) (~~~(addr (x))) true).2 (by rw [cmpStep,R45_13,A45_9] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
  have small := SeenSize.u64At_lt m (a.records+p+24)
  rw [h2] at small
  have B46 : ConditionHolds .EQ s46.pstate = false := by
    rw [C46,condEQ]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',Bool.not_eq_false',beq_iff_eq,bne_iff_ne,ne_eq,
      decide_eq_true_eq,decide_eq_false_iff_not,Bool.false_eq_true, Bool.true_eq_false, iff_true, iff_false,BitVec.lt_def,← BitVec.toNat_inj,
      addrVal (by omega : (v) < 2^64), addrVal (by omega : (x) < 2^64)]
    omega
  obtain ⟨s47,F47,H47,Q47,K47⟩ := takeBranch ha H46 (.bCond .EQ (24)) (by decide) rfl 47
    (by
      rw [condBranch _ _ .EQ _ false B46]
      change s46.setPC (s46.pc + (4)) = _
      rw [H46.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s47 H47
    ((K47 0).trans ((K46 0).trans ((K45 0 (by decide) (by decide)).trans R44_0)))
    ((K47 2).trans ((K46 2).trans ((K45 2 (by decide) (by decide)).trans R44_2)))
    ((K47 7).trans ((K46 7).trans ((K45 7 (by decide) (by decide)).trans R44_7)))
    ((K47 5).trans ((K46 5).trans ((K45 5 (by decide) (by decide)).trans R44_5)))
    ((K47 8).trans ((K46 8).trans ((K45 8 (by decide) (by decide)).trans R44_8)))
    ((K47 4).trans ((K46 4).trans ((K45 4 (by decide) (by decide)).trans R44_4)))
    ((K47 6).trans ((K46 6).trans ((K45 6 (by decide) (by decide)).trans R44_6)))
    ((K47 9).trans ((K46 9).trans ((K45 9 (by decide) (by decide)).trans R44_9)))
    ((K47 11).trans ((K46 11).trans ((K45 11 (by decide) (by decide)).trans R44_11)))
    ((K47 12).trans ((K46 12).trans ((K45 12 (by decide) (by decide)).trans R44_12)))
  exact ⟨f,F45 _ _ (F46 _ _ (F47 _ _ (walk))),post⟩

private theorem skipRecordTo14 (ha : admitted e m a) (he : Entry m a) {i j x p v : Nat}
    (h0 : p+16 ≤ used a.draft) (_h1 : p % 8 = 0) (h2 : u64At m (a.records+p+8) = v) (_h3 : v < 2^32)
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p14 i j x (p + (16 + roundUp8 v))) vout tail) :
    (W e m a) (.p17 i j x p) vout (skipRecord p .arm ++ tail) := by
  intro s47 H47 R47_0 R47_2 R47_7 R47_5 R47_8 R47_4 R47_6 R47_9 R47_11 R47_12
  obtain ⟨s48,F48,H48,D48,K48⟩ := putReg
    (readStep ha H47 13 12 8 (a.records+(p+8)) (by decide) (by decide) rfl
      (by rw [R47_12,addrSum];rw [Nat.add_assoc])
      (fun _ hj => Or.inr (Or.inr (withinRead he.recordsFit (by omega : p+8+8 ≤ used a.draft) hj)))) (by decide)
  have R48_13 : get s48 13 = addr (v) := by rw [D48,← Nat.add_assoc,h2]
  obtain ⟨s49,F49,H49,R49_13,K49⟩ := putReg
    (logicalStep ha H48 13 (addr (v+(23))) (by decide) (by decide) (immOp .ADD 13 13 23) rfl
      (by rw [incStep,R48_13,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s50,F50,H50,R50_13,K50⟩ := putReg
    (logicalStep ha H49 13 (addr (16 + roundUp8 v)) (by decide) (by decide) (.logicalImm .W64 .AND (r 13) (r 13) (-8)) rfl
      (by rw [maskStep,R49_13]; exact congrArg (fun w => (put s49 13 w).advancePC) (padded v))
      (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩) rfl rfl) (by decide)
  have A50_11 := ((K50 11 (by decide) (by decide)).trans ((K49 11 (by decide) (by decide)).trans ((K48 11 (by decide) (by decide)).trans R47_11)))
  obtain ⟨s51,F51,H51,R51_11,K51⟩ := putReg
    (logicalStep ha H50 11 (addr (p+(16 + roundUp8 v))) (by decide) (by decide) (regOp .ADD (r 11) (r 11) (r 13)) rfl
      (by rw [addRegStep,A50_11,R50_13,← addrSum p (16 + roundUp8 v)] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s52,F52,H52,Q52,K52⟩ := takeBranch ha H51 (.b (-52)) (by decide) rfl 38
    (by
      change s51.setPC (s51.pc + (-52)) = _
      rw [H51.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s52 H52
    ((K52 0).trans ((K51 0 (by decide) (by decide)).trans ((K50 0 (by decide) (by decide)).trans ((K49 0 (by decide) (by decide)).trans ((K48 0 (by decide) (by decide)).trans R47_0)))))
    ((K52 2).trans ((K51 2 (by decide) (by decide)).trans ((K50 2 (by decide) (by decide)).trans ((K49 2 (by decide) (by decide)).trans ((K48 2 (by decide) (by decide)).trans R47_2)))))
    ((K52 7).trans ((K51 7 (by decide) (by decide)).trans ((K50 7 (by decide) (by decide)).trans ((K49 7 (by decide) (by decide)).trans ((K48 7 (by decide) (by decide)).trans R47_7)))))
    ((K52 5).trans ((K51 5 (by decide) (by decide)).trans ((K50 5 (by decide) (by decide)).trans ((K49 5 (by decide) (by decide)).trans ((K48 5 (by decide) (by decide)).trans R47_5)))))
    ((K52 8).trans ((K51 8 (by decide) (by decide)).trans ((K50 8 (by decide) (by decide)).trans ((K49 8 (by decide) (by decide)).trans ((K48 8 (by decide) (by decide)).trans R47_8)))))
    ((K52 4).trans ((K51 4 (by decide) (by decide)).trans ((K50 4 (by decide) (by decide)).trans ((K49 4 (by decide) (by decide)).trans ((K48 4 (by decide) (by decide)).trans R47_4)))))
    ((K52 6).trans ((K51 6 (by decide) (by decide)).trans ((K50 6 (by decide) (by decide)).trans ((K49 6 (by decide) (by decide)).trans ((K48 6 (by decide) (by decide)).trans R47_6)))))
    ((K52 9).trans ((K51 9 (by decide) (by decide)).trans ((K50 9 (by decide) (by decide)).trans ((K49 9 (by decide) (by decide)).trans ((K48 9 (by decide) (by decide)).trans R47_9)))))
    ((K52 11).trans R51_11)
  exact ⟨f,F48 _ _ (F49 _ _ (F50 _ _ (F51 _ _ (F52 _ _ (walk))))),post⟩

private theorem bothTickTo19 (ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p19 i (j+8)) vout tail) :
    (W e m a) (.p18 i j) vout (bothTick .arm ++ tail) := by
  intro s52 H52 R52_0 R52_2 R52_7 R52_5 R52_8 R52_4 R52_6
  obtain ⟨s53,F53,H53,R53_6,K53⟩ := putReg
    (logicalStep ha H52 6 (addr (j+(8))) (by decide) (by decide) (immOp .ADD 6 6 8) rfl
      (by rw [incStep,R52_6,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨f,walk,post⟩ := rest s53 H53
    ((K53 0 (by decide) (by decide)).trans R52_0)
    ((K53 2 (by decide) (by decide)).trans R52_2)
    ((K53 7 (by decide) (by decide)).trans R52_7)
    ((K53 5 (by decide) (by decide)).trans R52_5)
    ((K53 8 (by decide) (by decide)).trans R52_8)
    ((K53 4 (by decide) (by decide)).trans R52_4)
    R53_6
  exact ⟨f,F53 _ _ (walk),post⟩

private theorem leftTickTo9 (ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 (i+8) j) vout tail) :
    (W e m a) (.p19 i j) vout (leftTick .arm ++ tail) := by
  intro s53 H53 R53_0 R53_2 R53_7 R53_5 R53_8 R53_4 R53_6
  obtain ⟨s54,F54,H54,R54_4,K54⟩ := putReg
    (logicalStep ha H53 4 (addr (i+(8))) (by decide) (by decide) (immOp .ADD 4 4 8) rfl
      (by rw [incStep,R53_4,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s55,F55,H55,Q55,K55⟩ := takeBranch ha H54 (.b (-112)) (by decide) rfl 26
    (by
      change s54.setPC (s54.pc + (-112)) = _
      rw [H54.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s55 H55
    ((K55 0).trans ((K54 0 (by decide) (by decide)).trans R53_0))
    ((K55 2).trans ((K54 2 (by decide) (by decide)).trans R53_2))
    ((K55 7).trans ((K54 7 (by decide) (by decide)).trans R53_7))
    ((K55 5).trans ((K54 5 (by decide) (by decide)).trans R53_5))
    ((K55 8).trans ((K54 8 (by decide) (by decide)).trans R53_8))
    ((K55 4).trans R54_4)
    ((K55 6).trans ((K54 6 (by decide) (by decide)).trans R53_6))
  exact ⟨f,F54 _ _ (F55 _ _ (walk)),post⟩

private theorem rightTickTo9 (ha : admitted e m a) (_he : Entry m a) {i j : Nat}
    {vout : Nat} {tail : List Row} (rest : (W e m a) (.p9 i (j+8)) vout tail) :
    (W e m a) (.p20 i j) vout (rightTick .arm ++ tail) := by
  intro s55 H55 R55_0 R55_2 R55_7 R55_5 R55_8 R55_4 R55_6
  obtain ⟨s56,F56,H56,R56_6,K56⟩ := putReg
    (logicalStep ha H55 6 (addr (j+(8))) (by decide) (by decide) (immOp .ADD 6 6 8) rfl
      (by rw [incStep,R55_6,← addrSum] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s57,F57,H57,Q57,K57⟩ := takeBranch ha H56 (.b (-120)) (by decide) rfl 26
    (by
      change s56.setPC (s56.pc + (-120)) = _
      rw [H56.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := rest s57 H57
    ((K57 0).trans ((K56 0 (by decide) (by decide)).trans R55_0))
    ((K57 2).trans ((K56 2 (by decide) (by decide)).trans R55_2))
    ((K57 7).trans ((K56 7 (by decide) (by decide)).trans R55_7))
    ((K57 5).trans ((K56 5 (by decide) (by decide)).trans R55_5))
    ((K57 8).trans ((K56 8 (by decide) (by decide)).trans R55_8))
    ((K57 4).trans ((K56 4 (by decide) (by decide)).trans R55_4))
    ((K57 6).trans R56_6)
  exact ⟨f,F56 _ _ (F57 _ _ (walk)),post⟩

private theorem miss (ha : admitted e m a) (he : Entry m a) : (W e m a) .p21 0 (doneRows .arm) := by
  intro s57 H57
  obtain ⟨s58,F58,H58,R58_9,K58⟩ := putReg
    (logicalStep ha H57 9 (addr (0)) (by decide) (by decide) (movZ 9 0) rfl
      (movZStep _ _ _ _)
      (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨s59,F59,H59,Q59,K59⟩ := takeBranch ha H58 (.b (8)) (by decide) rfl 60
    (by
      change s58.setPC (s58.pc + (8)) = _
      rw [H58.pc,pcAt,BitVec.add_assoc] <;> rfl)
    rfl rfl (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := finish he ha s59 H59 0 (by decide) ((K59 9).trans R58_9)
  exact ⟨f,F58 _ _ (F59 _ _ (walk)),post⟩

private theorem hit (ha : admitted e m a) (he : Entry m a) : (W e m a) .p22 1 (accept .arm ++ publishFlag .arm) := by
  intro s59 H59
  obtain ⟨s60,F60,H60,R60_9,K60⟩ := putReg
    (logicalStep ha H59 9 (addr (1)) (by decide) (by decide) (movZ 9 1) rfl
      (movZStep _ _ _ _)
      (Event.mk.injEq .. |>.mpr ⟨H59.pc,H59.sp,rfl,rfl⟩) rfl rfl) (by decide)
  obtain ⟨f,walk,post⟩ := finish he ha s60 H60 1 (by decide) R60_9
  exact ⟨f,F60 _ _ (walk),post⟩


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref a) (footprint e a) := by
  have H0 : Ready e a 0 e.state := by
    exact ⟨by simpa [pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have st : Steps a m .arm (W e m a) :=
    ⟨checkSizeTo21 ha he,
     checkSizeTo1 ha he,
     checkAlignmentTo21 ha he,
     checkAlignmentTo2 ha he,
     checkFirstTo21 ha he,
     checkFirstTo3 ha he,
     checkMiddleTo21 ha he,
     checkMiddleTo4 ha he,
     checkResidueTo21 ha he,
     checkResidueTo5 ha he,
     checkEndTo21 ha he,
     checkEndTo6 ha he,
     checkInnerTo21 ha he,
     checkInnerTo7 ha he,
     checkSecondTo21 ha he,
     checkSecondTo8 ha he,
     setStartTo9 ha he,
     leftEndTo21 ha he,
     leftEndTo10 ha he,
     rightEndTo21 ha he,
     rightEndTo11 ha he,
     loadPairTo19 ha he,
     loadPairTo12 ha he,
     compareGreaterTo20 ha he,
     compareGreaterTo13 ha he,
     resetRecordsTo14 ha he,
     recordEndTo22 ha he,
     recordEndTo15 ha he,
     loadTopicTo17 ha he,
     loadTopicTo16 ha he,
     readProposerTo18 ha he,
     readProposerTo17 ha he,
     skipRecordTo14 ha he,
     bothTickTo19 ha he,
     leftTickTo9 ha he,
     rightTickTo9 ha he,
     miss ha he,hit ha he⟩
  exact startRun st he e.state H0 (ha.2.argRegs 0 (by simp [argsList]))
    (ha.2.argRegs 1 (by simp [argsList])) (ha.2.argRegs 2 (by simp [argsList]))

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨
    (∃ d n, d+n ≤ a.size ∧ x = ⟨false,addr (a.bytes+d),n⟩) ∨
    (∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.lengths+d),8⟩) ∨
    (∃ d, d+8 ≤ used a.draft ∧ x = ⟨false,addr (a.records+d),8⟩)
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e a) (stepBound m a) := by
  have ok := pathOk a .arm m he
  refine ⟨?_,?_,?_,by rw [footprint,List.length_map];exact ok.1⟩
  · intro ev hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    rfl
  · simp [calls,footprint,List.filterMap_map,Function.comp_def,observe]
  · intro x hx
    obtain ⟨ev,hev,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨⟨i,t⟩,hr,rfl⟩ := List.mem_map.mp hev
    have h := ok.2 _ hr
    cases t <;> simp only [observe,List.mem_singleton,List.not_mem_nil] at hx
    · exact .inr (.inl ⟨_,_,h,hx⟩)
    · exact .inr (.inr (.inl ⟨_,h,hx⟩))
    · exact .inr (.inr (.inr ⟨_,h,hx⟩))
    · exact .inl hx

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,n,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (withinRead he.bytesFit hd (List.mem_range.mp hj))
  · exact Or.inr (Or.inl (withinRead he.lengthsFit hd (List.mem_range.mp hj)))
  · exact Or.inr (Or.inr (withinRead he.recordsFit hd (List.mem_range.mp hj)))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame⟩ := runOK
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



private theorem sameLog {e₁ e₂ : Env} (a : Args) (hp : SamePublic e₁ e₂) :
    footprint e₁ a = footprint e₂ a := by
  unfold footprint
  apply List.map_congr_left
  intro r _
  simp only [observe,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog a hp
  have hs := (safety e₁ m₁ a he₁).silent
  have ht := (safety e₂ m₂ a he₂).silent
  generalize footprint e₁ a = l at hs same ⊢
  generalize footprint e₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.ProduceTakesSlashing.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog a hp)

private def sampleArgs : Args := ⟨0x2000038, 0x2010000, 0x2020000, 0x2100000, 0, 0, 0, 0, 0, [], [], []⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_ : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 252 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.bytes)).write 1 (addr sampleArgs.lengths)).write 2 (addr sampleArgs.records)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 252
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 252 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 252),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 252 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 252 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 252))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | rfl | decide |
      exact True.intro | (intro h; exact False.elim ((show ¬464 ≤ sampleArgs.size by decide) h)) |
      (intro h; exact False.elim ((show ¬outer sampleArgs by decide) h)) |
      (intro h; exact False.elim ((show ¬framed sampleArgs by decide) h))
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 252 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 16) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 0) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)



end Lantern.ARM64.ProduceTakesSlashing
