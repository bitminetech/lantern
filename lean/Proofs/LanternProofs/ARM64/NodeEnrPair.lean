import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.NodeEnrPair
import LanternModels.ARM64.lantern_node_enr_pairImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeEnrPair

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEnrPair
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 128*a.count+16

abbrev words := lantern_node_enr_pair.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)
private abbrev shortField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W32 .W32 false (r dst) (.Offset (r base) off)
private def publish : Instr := .str .X64 (r 11) (.Offset (r 3) 0)
private def oneKind : Instr := .addSubImm .W64 .SUBS .xzr (r 11) 1 false

def instrs : Array Instr :=
  #[field 9 0 128,immOp .ADD 0 0 136,field 10 2 0,immOp .ADD 2 2 8,
    .cbz .W64 false (r 9) 96,shortField 11 0 4,regOp .SUBS .xzr (r 11) (r 10),.bCond .NE 72,
    shortField 11 0 0,regOp .ADD (r 11) (r 1) (r 11),immOp .ADD 12 10 0,
    .cbz .W64 false (r 12) 36,immOp .SUB 12 12 1,regOp .ADD (r 13) (r 11) (r 12),
    octet 13 13,regOp .ADD (r 14) (r 2) (r 12),octet 14 14,
    regOp .SUBS .xzr (r 13) (r 14),.bCond .NE 28,.b (-32),
    shortField 11 0 16,oneKind,.bCond .NE 24,field 11 0 8,.b 20,
    immOp .ADD 0 0 24,immOp .SUB 9 9 1,.b (-92),movZ 11 0,publish,movZ 0 0,retInst]

theorem decoded (i : Fin 32) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 128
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 32} (pc : s.pc = pcAt e i.val) :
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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 3) (get s 11))).advancePC := by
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
  have hsize : e.prog.code.length = 128 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 128 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 32}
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
  [⟨pcAt e 29,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 30, quiet e 31]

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
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 29 b)
    (n : Nat) (bound : n < 2^64) (index : get b 11 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 30 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 31 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨31,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 31 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 29,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨29,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 3)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 30) :=
    one (s := c) (i := ⟨30,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,1⟩],none⟩

private theorem Ready.update {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (j : Nat) (v : BitVec 64) (small : j < 18) (ne : 3#5 ≠ BitVec.ofNat 5 j) :
    Ready e a (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
  · rw [getNext,getPutOther _ _ _ _ ne,h.out]
  · intro k lo hi
    rw [getNext,getPutOther _ _ _ _ (apartReg lo hi small),h.saved k lo hi]

private theorem Ready.jump {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (j : Nat) (off : BitVec 64) (ok : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc+off)) :=
  ⟨pcForward h.pc off ok,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem loadOctet (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base) 1 = true) :
    p.evalInst (octet dst base) s =
      (put s dst ((s.mem.read8 (get s base)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base))) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  rfl

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  rw [← condEQ]
  rfl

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


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {k : Nat} {s : State}

private theorem immAdd (p : Program) (s : State) (d b : Nat) (n : BitVec 12) :
    p.evalInst (immOp .ADD d b n) s = (put s d (get s b + n.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    addWithCarry64_false_res] <;> rfl

private theorem immDec (p : Program) (s : State) (d : Nat) :
    p.evalInst (immOp .SUB d d 1) s = (put s d (get s d - 1)).advancePC := by
  change (put s d (AddWithCarry64 (get s d) (~~~1) true).1).advancePC = _
  rw [subResult]

private theorem predAddr (n : Nat) : addr (n+1) - 1 = addr n := by
  unfold addr;rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _

private theorem as32 (ha : admitted e m a) (p : Nat) :
    (e.state.mem.read32 (addr p)).zeroExtend 64 = addr (u32At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,read32_toNat_eq_u32At _ m ha.2.memory,BitVec.toNat_ofNat]

private theorem Ready.flags (h : Ready e a k s) (p : PState) :
    Ready e a (k+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem Ready.pcChange (h : Ready e a k s) (j : Nat) :
    Ready e a j (s.setPC (pcAt e j)) :=
  ⟨rfl,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem eqAddr (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem zeroJump (p : Program) (h : Ready e a k s) (d : Nat) (off : BitVec 64) (j : Nat)
    (dest : addr (4*k) + off = addr (4*j)) (n : Nat) (v : get s d = addr n) (hn : n < 2^64) :
    p.evalInst (.cbz .W64 false (r d) off) s =
      s.setPC (pcAt e (if n = 0 then j else k+1)) := by
  have test : get s d = 0 ↔ n = 0 := by rw [v];exact eqAddr n 0 hn (by decide)
  have br : p.evalInst (.cbz .W64 false (r d) off) s =
      (if get s d = 0 then s.setPC (s.pc+off) else s.advancePC) := by
    change _ = (if s.readReg64 (r d) = 0 then _ else _)
    simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq,ne_eq]
  rw [br]
  simp only [test,pcForward h.pc off dest]
  split
  · exact congrArg s.setPC (pcForward h.pc off dest)
  · exact congrArg s.setPC (advancePcAt h.pc)

private theorem cmpJump (p : Program) (h : Ready e a k s) (off : BitVec 64) (j : Nat)
    (dest : addr (4*k) + off = addr (4*j)) (x y : BitVec 64)
    (flags : s.pstate = (AddWithCarry64 x (~~~y) true).2) (ok : Prop) [Decidable ok]
    (eq : x = y ↔ ok) :
    p.evalInst (.bCond .NE off) s = s.setPC (pcAt e (if ok then k+1 else j)) := by
  change (if ConditionHolds .NE s.pstate then s.setPC (s.pc+off) else s.advancePC) = _
  rw [flags,condNE]
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,eq,pcForward h.pc off dest]
  by_cases q : ok
  · simp only [q,not_true_eq_false,ite_false,ite_true];exact congrArg s.setPC (advancePcAt h.pc)
  · simp only [q,not_false_eq_true,ite_true,ite_false];exact congrArg s.setPC (pcForward h.pc off dest)


def failLog (e : Env) (a : Args) := quiet e 28 :: finishLog e a

def selected (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : List Event :=
  shortLog e 20 (row a i+16) :: quiet e 21 :: quiet e 22 ::
    (if kind m a i = 1 then readLog e 23 (row a i+8) :: quiet e 24 :: finishLog e a
     else failLog e a)

def checkLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (next : List Event) :
    Nat → List Event
  | 0 => quiet e 11 :: selected e m a i
  | j+1 => quiet e 11 :: quiet e 12 :: quiet e 13 :: byteLog e 14 (keyPtr m a i+j) ::
    quiet e 15 :: byteLog e 16 (a.query+8+j) :: quiet e 17 :: quiet e 18 ::
    (if hit m a i j then quiet e 19 :: checkLog e m a i next j else next)

def advance (e : Env) (l : List Event) := quiet e 25 :: quiet e 26 :: quiet e 27 :: l

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 4 :: failLog e a
  | n+1 => quiet e 4 :: shortLog e 5 (row a i+4) :: quiet e 6 :: quiet e 7 ::
    (if keyLen m a i = a.len then shortLog e 8 (row a i) :: quiet e 9 :: quiet e 10 ::
      checkLog e m a i (advance e (scan e m a (i+1) n)) a.len
     else advance e (scan e m a (i+1) n))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.enr+128) :: quiet e 1 :: readLog e 2 a.query :: quiet e 3 ::
  scan e m a 0 a.count

private structure Row (e : Env) (a : Args) (i n : Nat) (s : State) (k : Nat) : Prop where
  atPC : Ready e a k s
  ptr : get s 0 = addr (row a i)
  data : get s 1 = addr a.bytes
  query : get s 2 = addr (a.query+8)
  left : get s 9 = addr n
  len : get s 10 = addr a.len

private theorem absent (he : Entry m a) (ha : admitted e m a)
    (s28 : State) (h28 : Ready e a 28 s28) :
    Runs e m a s28 0 (failLog e a) := by
  let s29 := (put s28 11 (0)).advancePC
  have w28 : Fragment e s28 s29 (quiet e 28) := by
    apply one (s := s28) (i := ⟨28,by decide⟩) ha.1 (h28.mem.symm ▸ ha.2.loaded) h28.running h28.pc rfl rfl
    · change e.prog.evalInst (movZ 11 0) s28 = _
      exact movZStep e.prog s28 11 0 <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,rfl,rfl⟩
  have h29 : Ready e a 29 s29 := h28.update 11 _ (by decide) (by decide)
  have rest := finish he ha s29 h29 0 (by decide) (by simp (config := {decide := true}) only [s29,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero])
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,w28 _ _ (walk),post⟩

private theorem readResult (he : Entry m a) (ha : admitted e m a) {i : Nat} (hi : i < a.count)
    (s23 : State) (h23 : Ready e a 23 s23)
    (hp : get s23 0 = addr (row a i)) :
    Runs e m a s23 (descriptor m a i) (readLog e 23 (row a i+8) :: quiet e 24 :: finishLog e a) := by
  have loc23 : get s23 0 + 8#64 = addr (row a i+8) := by
    simp (config := {decide := true}) only [hp,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
    exact (BitVec.ofNat_add ..).symm
  have cov23 : Covers a (row a i+8) 8 := rowRead he hi (by omega) (by omega)
  let s24 := (put s23 11 (addr (descriptor m a i))).advancePC
  have w23 : Fragment e s23 s24 (readLog e 23 (row a i+8)) := by
    apply one (s := s23) (i := ⟨23,by decide⟩) ha.1 (h23.mem.symm ▸ ha.2.loaded) h23.running h23.pc rfl rfl
    · change e.prog.evalInst (field 11 0 8#64) s23 = _
      have can : s23.mem.canRead (get s23 0 + 8#64) 8 = true := by
        rw [loc23,h23.mem]
        exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (cov23 j hj))
      rw [loadField _ _ _ _ _ can,loc23,h23.mem,uintRead e ha] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc23,rfl⟩
  have h24 : Ready e a 24 s24 := h23.update 11 _ (by decide) (by decide)
  let t := s24.setPC (s24.pc+(20))
  have w24 : Fragment e s24 t (quiet e 24) :=
    one (s := s24) (i := ⟨24,by decide⟩) ha.1 (h24.mem.symm ▸ ha.2.loaded) h24.running h24.pc rfl rfl
      rfl (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩)
  have ht : Ready e a 29 t := h24.jump 29 (20) (by decide)
  have rest := finish he ha t ht (descriptor m a i) (U256Lo.u64At_lt _ _) (by simp (config := {decide := true}) only [t,s24,hp,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero])
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,w23 _ _ (w24 _ _ (walk)),post⟩

private theorem selectRow (he : Entry m a) (ha : admitted e m a) {i : Nat} (hi : i < a.count)
    (s20 : State) (h20 : Ready e a 20 s20)
    (hp : get s20 0 = addr (row a i)) :
    Runs e m a s20 (if kind m a i = 1 then descriptor m a i else 0) (selected e m a i) := by
  have loc20 : get s20 0 + 16#64 = addr (row a i+16) := by
    simp (config := {decide := true}) only [hp,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
    exact (BitVec.ofNat_add ..).symm
  have cov20 : Covers a (row a i+16) 4 := rowRead he hi (by omega) (by omega)
  let s21 := (put s20 11 (addr (kind m a i))).advancePC
  have w20 : Fragment e s20 s21 (shortLog e 20 (row a i+16)) := by
    apply one (s := s20) (i := ⟨20,by decide⟩) ha.1 (h20.mem.symm ▸ ha.2.loaded) h20.running h20.pc rfl rfl
    · change e.prog.evalInst (shortField 11 0 16#64) s20 = _
      have can : s20.mem.canRead (get s20 0 + 16#64) 4 = true := by
        rw [loc20,h20.mem]
        exact canRead4_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (cov20 j hj))
      rw [loadShort _ _ _ _ _ can,loc20,h20.mem,as32 ha] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc20,rfl⟩
  have h21 : Ready e a 21 s21 := h20.update 11 _ (by decide) (by decide)
  let s22 := (s21.setPState (AddWithCarry64 (addr (kind m a i)) (~~~(1)) true).2).advancePC
  have w21 : Fragment e s21 s22 (quiet e 21) := by
    apply one (s := s21) (i := ⟨21,by decide⟩) ha.1 (h21.mem.symm ▸ ha.2.loaded) h21.running h21.pc rfl rfl
    · change e.prog.evalInst (oneKind) s21 = _
      change (s21.setPState (AddWithCarry64 (get s21 11) (~~~1) true).2).advancePC = _
      simp (config := {decide := true}) only [s21,hp,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h21.pc,h21.sp,rfl,rfl⟩
  have h22 : Ready e a 22 s22 := h21.flags _
  let jmp := if kind m a i = 1 then 23 else 28
  let t := s22.setPC (pcAt e jmp)
  have w22 : Fragment e s22 t (quiet e 22) :=
    one (s := s22) (i := ⟨22,by decide⟩) ha.1 (h22.mem.symm ▸ ha.2.loaded) h22.running h22.pc rfl rfl
      (cmpJump e.prog h22 24 28 (by decide) (addr (kind m a i)) (1) rfl (kind m a i = 1) (eqAddr _ 1 (u32Bound _ _) (by decide))) (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩)
  have ht : Ready e a jmp t := h22.pcChange jmp

  unfold selected
  by_cases ok : kind m a i = 1
  · rw [ite_eq_left ok,ite_eq_left ok]
    have hp' : get t 0 = addr (row a i) := by
      simp (config := {decide := true}) only [t,s22,s21,hp,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
    have z : jmp = 23 := ite_eq_left ok
    rw [z] at ht
    have rest := readResult he ha hi t ht hp'
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w20 _ _ (w21 _ _ (w22 _ _ (walk))),post⟩
  · rw [ite_eq_right ok,ite_eq_right ok]
    have z : jmp = 28 := ite_eq_right ok
    rw [z] at ht
    have rest := absent he ha t ht
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w20 _ _ (w21 _ _ (w22 _ _ (walk))),post⟩

private theorem advanceRow (ha : admitted e m a) {i n : Nat}
    (next : ∀ t, Row e a (i+1) n t 4 → Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s25 : State) (h : Row e a i (n+1) s25 25) :
    Runs e m a s25 (search m a (i+1) n) (advance e (scan e m a (i+1) n)) := by
  have h25 := h.atPC
  let s26 := (put s25 0 (addr (row a i+24))).advancePC
  have w25 : Fragment e s25 s26 (quiet e 25) := by
    apply one (s := s25) (i := ⟨25,by decide⟩) ha.1 (h25.mem.symm ▸ ha.2.loaded) h25.running h25.pc rfl rfl
    · change e.prog.evalInst (immOp .ADD 0 0 24) s25 = _
      rw [immAdd]
      simp (config := {decide := true}) only [h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
      unfold s26 addr
      rw [BitVec.ofNat_add (n := 64) (row a i) 24] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h25.pc,h25.sp,rfl,rfl⟩
  have h26 : Ready e a 26 s26 := h25.update 0 _ (by decide) (by decide)
  let s27 := (put s26 9 (addr n)).advancePC
  have w26 : Fragment e s26 s27 (quiet e 26) := by
    apply one (s := s26) (i := ⟨26,by decide⟩) ha.1 (h26.mem.symm ▸ ha.2.loaded) h26.running h26.pc rfl rfl
    · change e.prog.evalInst (immOp .SUB 9 9 1) s26 = _
      rw [immDec]
      simp (config := {decide := true}) only [s26,h.ptr,h.data,h.query,h.left,h.len,predAddr,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h26.pc,h26.sp,rfl,rfl⟩
  have h27 : Ready e a 27 s27 := h26.update 9 _ (by decide) (by decide)
  let t := s27.setPC (s27.pc+(-92))
  have w27 : Fragment e s27 t (quiet e 27) :=
    one (s := s27) (i := ⟨27,by decide⟩) ha.1 (h27.mem.symm ▸ ha.2.loaded) h27.running h27.pc rfl rfl
      rfl (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩)
  have ht : Ready e a 4 t := h27.jump 4 (-92) (by decide)
  have row' : Row e a (i+1) n t 4 := by
    refine ⟨ht,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [t,s27,s26,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
    congr 1

  have rest := next t row'
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,w25 _ _ (w26 _ _ (w27 _ _ (walk))),post⟩


private def choice (m : Lantern.Reference.Memory) (a : Args) (i n j : Nat) :=
  if matchesAt m a i j then (if kind m a i = 1 then descriptor m a i else 0)
  else search m a (i+1) n

private def tailLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  advance e (scan e m a (i+1) n)

private def NextRow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ t, Row e a i (n+1) t 25 → Runs e m a t (search m a (i+1) n) (tailLog e m a i n)

private def Bytes (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n j : Nat) :=
  ∀ t, Row e a i (n+1) t 11 → get t 11 = addr (keyPtr m a i) → get t 12 = addr j →
    Runs e m a t (choice m a i n j) (checkLog e m a i (tailLog e m a i n) j)

private theorem repeatStep (ha : admitted e m a) {i n j : Nat}
    (again : Bytes e m a i n j)
    (s19 : State) (h : Row e a i (n+1) s19 19)
    (ptr : get s19 11 = addr (keyPtr m a i)) (rem : get s19 12 = addr j) :
    Runs e m a s19 (choice m a i n j)
      (quiet e 19 :: checkLog e m a i (tailLog e m a i n) j) := by
  have h19 := h.atPC
  let t := s19.setPC (s19.pc+(-32))
  have w19 : Fragment e s19 t (quiet e 19) :=
    one (s := s19) (i := ⟨19,by decide⟩) ha.1 (h19.mem.symm ▸ ha.2.loaded) h19.running h19.pc rfl rfl
      rfl (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩)
  have ht : Ready e a 11 t := h19.jump 11 (-32) (by decide)
  have row' : Row e a i (n+1) t 11 := by
    refine ⟨ht,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [t,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
  have rest := again t row' (by simp (config := {decide := true}) only [t,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]) (by simp (config := {decide := true}) only [t,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero])
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,w19 _ _ (walk),post⟩


private theorem compareStep (he : Entry m a) (ha : admitted e m a) {i n j : Nat}
    (hi : i < a.count) (len : keyLen m a i = a.len) (hj : j < a.len)
    (next : NextRow e m a i n) (again : Bytes e m a i n j)
    (s12 : State) (h : Row e a i (n+1) s12 12)
    (ptr : get s12 11 = addr (keyPtr m a i)) (rem : get s12 12 = addr (j+1)) :
    Runs e m a s12 (choice m a i n (j+1))
      (quiet e 12 :: quiet e 13 :: byteLog e 14 (keyPtr m a i+j) ::
        quiet e 15 :: byteLog e 16 (a.query+8+j) :: quiet e 17 :: quiet e 18 ::
        (if hit m a i j then quiet e 19 :: checkLog e m a i (tailLog e m a i n) j
         else tailLog e m a i n)) := by
  have h12 := h.atPC
  let s13 := (put s12 12 (addr j)).advancePC
  have w12 : Fragment e s12 s13 (quiet e 12) := by
    apply one (s := s12) (i := ⟨12,by decide⟩) ha.1 (h12.mem.symm ▸ ha.2.loaded) h12.running h12.pc rfl rfl
    · change e.prog.evalInst (immOp .SUB 12 12 1) s12 = _
      rw [immDec]
      simp (config := {decide := true}) only [h.ptr,h.data,h.query,h.left,h.len,ptr,rem,predAddr,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩
  have h13 : Ready e a 13 s13 := h12.update 12 _ (by decide) (by decide)
  let s14 := (put s13 13 (addr (keyPtr m a i+j))).advancePC
  have w13 : Fragment e s13 s14 (quiet e 13) := by
    apply one (s := s13) (i := ⟨13,by decide⟩) ha.1 (h13.mem.symm ▸ ha.2.loaded) h13.running h13.pc rfl rfl
    · change e.prog.evalInst (regOp .ADD (r 13) (r 11) (r 12)) s13 = _
      rw [addRegStep]
      simp (config := {decide := true}) only [s13,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
      rw [← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩
  have h14 : Ready e a 14 s14 := h13.update 13 _ (by decide) (by decide)
  have loc14 : get s14 13 + 0#64 = addr (keyPtr m a i+j) := by
    simp (config := {decide := true}) only [s14,s13,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
  have cov14 : Covers a (keyPtr m a i+j) 1 := keyRead he hi (by omega : j < keyLen m a i)
  let s15 := (put s14 13 ((m (addr (keyPtr m a i+j))).zeroExtend 64)).advancePC
  have w14 : Fragment e s14 s15 (byteLog e 14 (keyPtr m a i+j)) := by
    apply one (s := s14) (i := ⟨14,by decide⟩) ha.1 (h14.mem.symm ▸ ha.2.loaded) h14.running h14.pc rfl rfl
    · change e.prog.evalInst (octet 13 13) s14 = _
      have can : s14.mem.canRead (get s14 13) 1 = true := by
        rw [← BitVec.add_zero (get s14 13),loc14,h14.mem]
        exact ha.2.readPerm _ cov14.one
      rw [loadOctet _ _ _ _ can,← BitVec.add_zero (get s14 13),loc14,h14.mem,ha.2.memory] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc14,rfl⟩
  have h15 : Ready e a 15 s15 := h14.update 13 _ (by decide) (by decide)
  let s16 := (put s15 14 (addr (a.query+8+j))).advancePC
  have w15 : Fragment e s15 s16 (quiet e 15) := by
    apply one (s := s15) (i := ⟨15,by decide⟩) ha.1 (h15.mem.symm ▸ ha.2.loaded) h15.running h15.pc rfl rfl
    · change e.prog.evalInst (regOp .ADD (r 14) (r 2) (r 12)) s15 = _
      rw [addRegStep]
      simp (config := {decide := true}) only [s15,s14,s13,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
      rw [← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩
  have h16 : Ready e a 16 s16 := h15.update 14 _ (by decide) (by decide)
  have loc16 : get s16 14 + 0#64 = addr (a.query+8+j) := by
    simp (config := {decide := true}) only [s16,s15,s14,s13,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
  have cov16 : Covers a (a.query+8+j) 1 := queryRead he hj
  let s17 := (put s16 14 ((m (addr (a.query+8+j))).zeroExtend 64)).advancePC
  have w16 : Fragment e s16 s17 (byteLog e 16 (a.query+8+j)) := by
    apply one (s := s16) (i := ⟨16,by decide⟩) ha.1 (h16.mem.symm ▸ ha.2.loaded) h16.running h16.pc rfl rfl
    · change e.prog.evalInst (octet 14 14) s16 = _
      have can : s16.mem.canRead (get s16 14) 1 = true := by
        rw [← BitVec.add_zero (get s16 14),loc16,h16.mem]
        exact ha.2.readPerm _ cov16.one
      rw [loadOctet _ _ _ _ can,← BitVec.add_zero (get s16 14),loc16,h16.mem,ha.2.memory] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc16,rfl⟩
  have h17 : Ready e a 17 s17 := h16.update 14 _ (by decide) (by decide)
  let s18 := (s17.setPState (AddWithCarry64 ((m (addr (keyPtr m a i+j))).zeroExtend 64) (~~~((m (addr (a.query+8+j))).zeroExtend 64)) true).2).advancePC
  have w17 : Fragment e s17 s18 (quiet e 17) := by
    apply one (s := s17) (i := ⟨17,by decide⟩) ha.1 (h17.mem.symm ▸ ha.2.loaded) h17.running h17.pc rfl rfl
    · change e.prog.evalInst (regOp .SUBS .xzr (r 13) (r 14)) s17 = _
      rw [cmpStep]
      simp (config := {decide := true}) only [s17,s16,s15,s14,s13,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩
  have h18 : Ready e a 18 s18 := h17.flags _
  let jmp := if hit m a i j then 19 else 25
  let t := s18.setPC (pcAt e jmp)
  have w18 : Fragment e s18 t (quiet e 18) :=
    one (s := s18) (i := ⟨18,by decide⟩) ha.1 (h18.mem.symm ▸ ha.2.loaded) h18.running h18.pc rfl rfl
      (cmpJump e.prog h18 28 25 (by decide) ((m (addr (keyPtr m a i+j))).zeroExtend 64) ((m (addr (a.query+8+j))).zeroExtend 64) rfl (hit m a i j) (by unfold hit;bv_omega)) (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩)
  have ht : Ready e a jmp t := h18.pcChange jmp
  have row' : Row e a i (n+1) t jmp := by
    refine ⟨ht,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [t,s18,s17,s16,s15,s14,s13,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]

  by_cases ok : hit m a i j
  · have z : jmp = 19 := ite_eq_left ok
    rw [z] at row'
    have rest := repeatStep ha again t row' (by simp (config := {decide := true}) only [t,s18,s17,s16,s15,s14,s13,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]) (by simp (config := {decide := true}) only [t,s18,s17,s16,s15,s14,s13,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero])
    simp only [choice,matchesAt,ok,ite_true] at rest ⊢
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w12 _ _ (w13 _ _ (w14 _ _ (w15 _ _ (w16 _ _ (w17 _ _ (w18 _ _ (walk))))))),post⟩
  · have z : jmp = 25 := ite_eq_right ok
    rw [z] at row'
    have rest := next t row'
    simp only [choice,matchesAt,ok,ite_false,Bool.false_eq_true]
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w12 _ _ (w13 _ _ (w14 _ _ (w15 _ _ (w16 _ _ (w17 _ _ (w18 _ _ (walk))))))),post⟩

private theorem compareKey (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (len : keyLen m a i = a.len) (next : NextRow e m a i n)
    (j : Nat) (hj : j ≤ a.len) : Bytes e m a i n j := by
  induction j <;> intro s11 h ptr rem <;> have h11 := h.atPC
  · have small : 0 < 2^64 := by have := he.shortKey;omega
    let jmp := if 0 = 0 then 20 else 12
    let t := s11.setPC (pcAt e jmp)
    have w11 : Fragment e s11 t (quiet e 11) :=
      one (s := s11) (i := ⟨11,by decide⟩) ha.1 (h11.mem.symm ▸ ha.2.loaded) h11.running h11.pc rfl rfl
        (zeroJump e.prog h11 12 36 20 (by decide) (0) (rem) (small)) (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
    have ht : Ready e a jmp t := h11.pcChange jmp
    have z : jmp = 20 := by simp [jmp]
    rw [z] at ht
    have rest := selectRow he ha hi t ht (by simp (config := {decide := true}) only [t,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero])
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w11 _ _ (walk),post⟩

  · rename_i j ih
    have small : j+1 < 2^64 := by have := he.shortKey;omega
    let jmp := if j+1 = 0 then 20 else 12
    let t := s11.setPC (pcAt e jmp)
    have w11 : Fragment e s11 t (quiet e 11) :=
      one (s := s11) (i := ⟨11,by decide⟩) ha.1 (h11.mem.symm ▸ ha.2.loaded) h11.running h11.pc rfl rfl
        (zeroJump e.prog h11 12 36 20 (by decide) (j+1) (rem) (small)) (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
    have ht : Ready e a jmp t := h11.pcChange jmp
    have z : jmp = 12 := by simp [jmp]
    rw [z] at ht
    have row' : Row e a i (n+1) t 12 := by
      refine ⟨ht,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [t,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
    have rest := compareStep he ha hi len hj next (ih (by omega)) t row' (by simp (config := {decide := true}) only [t,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]) (by simp (config := {decide := true}) only [t,h.ptr,h.data,h.query,h.left,h.len,ptr,rem,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero])
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w11 _ _ (walk),post⟩


private theorem beginKey (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (len : keyLen m a i = a.len) (next : NextRow e m a i n)
    (s8 : State) (h : Row e a i (n+1) s8 8) :
    Runs e m a s8 (choice m a i n a.len)
      (shortLog e 8 (row a i) :: quiet e 9 :: quiet e 10 ::
        checkLog e m a i (tailLog e m a i n) a.len) := by
  have h8 := h.atPC
  have loc8 : get s8 0 + 0#64 = addr (row a i) := by
    simp (config := {decide := true}) only [h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
  have cov8 : Covers a (row a i) 4 := rowRead he hi (by omega) (by omega)
  let s9 := (put s8 11 (addr (keyOff m a i))).advancePC
  have w8 : Fragment e s8 s9 (shortLog e 8 (row a i)) := by
    apply one (s := s8) (i := ⟨8,by decide⟩) ha.1 (h8.mem.symm ▸ ha.2.loaded) h8.running h8.pc rfl rfl
    · change e.prog.evalInst (shortField 11 0 0#64) s8 = _
      have can : s8.mem.canRead (get s8 0 + 0#64) 4 = true := by
        rw [loc8,h8.mem]
        exact canRead4_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (cov8 j hj))
      rw [loadShort _ _ _ _ _ can,loc8,h8.mem,as32 ha] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc8,rfl⟩
  have h9 : Ready e a 9 s9 := h8.update 11 _ (by decide) (by decide)
  let s10 := (put s9 11 (addr (keyPtr m a i))).advancePC
  have w9 : Fragment e s9 s10 (quiet e 9) := by
    apply one (s := s9) (i := ⟨9,by decide⟩) ha.1 (h9.mem.symm ▸ ha.2.loaded) h9.running h9.pc rfl rfl
    · change e.prog.evalInst (regOp .ADD (r 11) (r 1) (r 11)) s9 = _
      rw [addRegStep]
      simp (config := {decide := true}) only [s9,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
      rw [← BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩
  have h10 : Ready e a 10 s10 := h9.update 11 _ (by decide) (by decide)
  let s11 := (put s10 12 (addr a.len)).advancePC
  have w10 : Fragment e s10 s11 (quiet e 10) := by
    apply one (s := s10) (i := ⟨10,by decide⟩) ha.1 (h10.mem.symm ▸ ha.2.loaded) h10.running h10.pc rfl rfl
    · change e.prog.evalInst (immOp .ADD 12 10 0) s10 = _
      rw [immAdd]
      simp (config := {decide := true}) only [s10,s9,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
      rw [show BitVec.zeroExtend 64 (0 : BitVec 12) = 0#64 from rfl,BitVec.add_zero] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩
  have h11 : Ready e a 11 s11 := h10.update 12 _ (by decide) (by decide)
  have row' : Row e a i (n+1) s11 11 := by
    refine ⟨h11,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s11,s10,s9,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
  have rest := compareKey he ha hi len next a.len (Nat.le_refl _) s11 row' (by simp (config := {decide := true}) only [s11,s10,s9,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]) (by simp (config := {decide := true}) only [s11,s10,s9,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero])
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,w8 _ _ (w9 _ _ (w10 _ _ (walk))),post⟩


private theorem tryRow (he : Entry m a) (ha : admitted e m a) {i n : Nat}
    (hi : i < a.count) (next : NextRow e m a i n)
    (s5 : State) (h : Row e a i (n+1) s5 5) :
    Runs e m a s5 (search m a i (n+1))
      (shortLog e 5 (row a i+4) :: quiet e 6 :: quiet e 7 ::
        (if keyLen m a i = a.len then shortLog e 8 (row a i) :: quiet e 9 :: quiet e 10 ::
          checkLog e m a i (tailLog e m a i n) a.len
         else tailLog e m a i n)) := by
  have h5 := h.atPC
  have loc5 : get s5 0 + 4#64 = addr (row a i+4) := by
    simp (config := {decide := true}) only [h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
    exact (BitVec.ofNat_add ..).symm
  have cov5 : Covers a (row a i+4) 4 := rowRead he hi (by omega) (by omega)
  let s6 := (put s5 11 (addr (keyLen m a i))).advancePC
  have w5 : Fragment e s5 s6 (shortLog e 5 (row a i+4)) := by
    apply one (s := s5) (i := ⟨5,by decide⟩) ha.1 (h5.mem.symm ▸ ha.2.loaded) h5.running h5.pc rfl rfl
    · change e.prog.evalInst (shortField 11 0 4#64) s5 = _
      have can : s5.mem.canRead (get s5 0 + 4#64) 4 = true := by
        rw [loc5,h5.mem]
        exact canRead4_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (cov5 j hj))
      rw [loadShort _ _ _ _ _ can,loc5,h5.mem,as32 ha] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,congrArg (fun p => [DataAccess.mk false p 4]) loc5,rfl⟩
  have h6 : Ready e a 6 s6 := h5.update 11 _ (by decide) (by decide)
  let s7 := (s6.setPState (AddWithCarry64 (addr (keyLen m a i)) (~~~(addr a.len)) true).2).advancePC
  have w6 : Fragment e s6 s7 (quiet e 6) := by
    apply one (s := s6) (i := ⟨6,by decide⟩) ha.1 (h6.mem.symm ▸ ha.2.loaded) h6.running h6.pc rfl rfl
    · change e.prog.evalInst (regOp .SUBS .xzr (r 11) (r 10)) s6 = _
      rw [cmpStep]
      simp (config := {decide := true}) only [s6,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩
  have h7 : Ready e a 7 s7 := h6.flags _
  let jmp := if keyLen m a i = a.len then 8 else 25
  let t := s7.setPC (pcAt e jmp)
  have w7 : Fragment e s7 t (quiet e 7) :=
    one (s := s7) (i := ⟨7,by decide⟩) ha.1 (h7.mem.symm ▸ ha.2.loaded) h7.running h7.pc rfl rfl
      (cmpJump e.prog h7 72 25 (by decide) (addr (keyLen m a i)) (addr a.len) rfl (keyLen m a i = a.len) (eqAddr _ _ (u32Bound _ _) (keyFits he i).2.2.2.1)) (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
  have ht : Ready e a jmp t := h7.pcChange jmp
  have row' : Row e a i (n+1) t jmp := by
    refine ⟨ht,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [t,s7,s6,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]

  by_cases ok : keyLen m a i = a.len
  · have z : jmp = 8 := ite_eq_left ok
    rw [z] at row'
    have rest := beginKey he ha hi ok next t row'
    simp only [search,ok,true_and,ite_true]
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w5 _ _ (w6 _ _ (w7 _ _ (walk))),post⟩
  · have z : jmp = 25 := ite_eq_right ok
    rw [z] at row'
    have rest := next t row'
    simp only [search,ok,false_and,ite_false]
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w5 _ _ (w6 _ _ (w7 _ _ (walk))),post⟩

private theorem loop (he : Entry m a) (ha : admitted e m a) (i n : Nat) (fit : i+n = a.count)
    (s4 : State) (h : Row e a i n s4 4) : Runs e m a s4 (search m a i n) (scan e m a i n) := by
  have h4 := h.atPC
  have small : n < 2^64 := by have := he.pairBound;omega
  induction n generalizing i s4 with
  | zero =>
    let jmp := if 0 = 0 then 28 else 5
    let t := s4.setPC (pcAt e jmp)
    have w4 : Fragment e s4 t (quiet e 4) :=
      one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc rfl rfl
        (zeroJump e.prog h4 9 96 28 (by decide) (0) (h.left) (small)) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
    have ht : Ready e a jmp t := h4.pcChange jmp
    have z : jmp = 28 := by simp [jmp]
    rw [z] at ht
    have rest := absent he ha t ht
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w4 _ _ (walk),post⟩

  | succ n ih =>
    let jmp := if n+1 = 0 then 28 else 5
    let t := s4.setPC (pcAt e jmp)
    have w4 : Fragment e s4 t (quiet e 4) :=
      one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc rfl rfl
        (zeroJump e.prog h4 9 96 28 (by decide) (n+1) (h.left) (small)) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
    have ht : Ready e a jmp t := h4.pcChange jmp
    have z : jmp = 5 := by simp [jmp]
    rw [z] at ht
    have row' : Row e a i (n+1) t 5 := by
      refine ⟨ht,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [t,h.ptr,h.data,h.query,h.left,h.len,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
    have next : NextRow e m a i n :=
      advanceRow ha (fun v hv => ih (i+1) (by omega) v hv hv.atPC (by omega))
    have rest := tryRow he ha (by omega) next t row'
    obtain ⟨f,walk,post⟩ := rest
    exact ⟨f,w4 _ _ (walk),post⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s0 := e.state
  have h0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have a0 : get s0 0 = addr a.enr := ha.2.argRegs 0 (by simp [argsList])
  have a1 : get s0 1 = addr a.bytes := ha.2.argRegs 1 (by simp [argsList])
  have a2 : get s0 2 = addr a.query := ha.2.argRegs 2 (by simp [argsList])
  have loc0 : get s0 0 + 128#64 = addr (a.enr+128) := by
    simp (config := {decide := true}) only [a0,a1,a2,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
    exact (BitVec.ofNat_add ..).symm
  have cov0 : Covers a (a.enr+128) 8 := pairsRead he
  let s1 := (put s0 9 (addr a.count)).advancePC
  have w0 : Fragment e s0 s1 (readLog e 0 (a.enr+128)) := by
    apply one (s := s0) (i := ⟨0,by decide⟩) ha.1 (h0.mem.symm ▸ ha.2.loaded) h0.running h0.pc rfl rfl
    · change e.prog.evalInst (field 9 0 128#64) s0 = _
      have can : s0.mem.canRead (get s0 0 + 128#64) 8 = true := by
        rw [loc0,h0.mem]
        exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (cov0 j hj))
      rw [loadField _ _ _ _ _ can,loc0,h0.mem,uintRead e ha,he.countEq] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc0,rfl⟩
  have h1 : Ready e a 1 s1 := h0.update 9 _ (by decide) (by decide)
  let s2 := (put s1 0 (addr (a.enr+136))).advancePC
  have w1 : Fragment e s1 s2 (quiet e 1) := by
    apply one (s := s1) (i := ⟨1,by decide⟩) ha.1 (h1.mem.symm ▸ ha.2.loaded) h1.running h1.pc rfl rfl
    · change e.prog.evalInst (immOp .ADD 0 0 136) s1 = _
      rw [immAdd]
      simp (config := {decide := true}) only [s1,a0,a1,a2,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
      unfold s2 addr
      rw [BitVec.ofNat_add (n := 64) a.enr 136] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,rfl,rfl⟩
  have h2 : Ready e a 2 s2 := h1.update 0 _ (by decide) (by decide)
  have loc2 : get s2 2 + 0#64 = addr (a.query) := by
    simp (config := {decide := true}) only [s2,s1,a0,a1,a2,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
  have cov2 : Covers a (a.query) 8 := lengthRead he
  let s3 := (put s2 10 (addr a.len)).advancePC
  have w2 : Fragment e s2 s3 (readLog e 2 (a.query)) := by
    apply one (s := s2) (i := ⟨2,by decide⟩) ha.1 (h2.mem.symm ▸ ha.2.loaded) h2.running h2.pc rfl rfl
    · change e.prog.evalInst (field 10 2 0#64) s2 = _
      have can : s2.mem.canRead (get s2 2 + 0#64) 8 = true := by
        rw [loc2,h2.mem]
        exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (cov2 j hj))
      rw [loadField _ _ _ _ _ can,loc2,h2.mem,uintRead e ha,he.lenEq] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc2,rfl⟩
  have h3 : Ready e a 3 s3 := h2.update 10 _ (by decide) (by decide)
  let s4 := (put s3 2 (addr (a.query+8))).advancePC
  have w3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (s := s3) (i := ⟨3,by decide⟩) ha.1 (h3.mem.symm ▸ ha.2.loaded) h3.running h3.pc rfl rfl
    · change e.prog.evalInst (immOp .ADD 2 2 8) s3 = _
      rw [immAdd]
      simp (config := {decide := true}) only [s3,s2,s1,a0,a1,a2,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
      unfold s4 addr
      rw [BitVec.ofNat_add (n := 64) a.query 8] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩
  have h4 : Ready e a 4 s4 := h3.update 2 _ (by decide) (by decide)
  have row' : Row e a 0 a.count s4 4 := by
    refine ⟨h4,?_,?_,?_,?_,?_⟩ <;> simp (config := {decide := true}) only [s4,s3,s2,s1,a0,a1,a2,row,Nat.mul_zero,Nat.add_zero,getNext,getPutOther,getPutSame,getPS,getPc,BitVec.add_zero]
  rw [ref_eq he]
  have rest := loop he ha 0 a.count (by omega) s4 row'
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (walk)))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ ∃ p n, Covers a p n ∧ x = ⟨false,addr p,n⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ ∃ p n, Covers a p n ∧ x = ⟨false,addr p,n⟩) :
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



private theorem Safe.read {l : List Event} {fuel : Nat} (h : Safe e a l fuel) (i : Nat)
    {p n : Nat} (cov : Covers a p n) :
    Safe e a (⟨pcAt e i,e.state.sp,[⟨false,addr p,n⟩],none⟩ :: l) (fuel+1) :=
  h.add i _ fun _ hx => Or.inr ⟨p,n,cov,List.mem_singleton.mp hx⟩

private theorem Safe.raise {l : List Event} {fuel bound : Nat} (h : Safe e a l fuel)
    (le : fuel ≤ bound) : Safe e a l bound :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 31).skip 30
  exact tail.add 29 [⟨true,addr a.out,8⟩] (by simp)


private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have miss : Safe e a (failLog e a) 4 := (safeFinish e a).skip 28
  have sel (i : Nat) (hi : i < a.count) : Safe e a (selected e m a i) 8 := by
    have endp : Safe e a (if kind m a i = 1 then readLog e 23 (row a i+8) :: quiet e 24 :: finishLog e a else failLog e a) 5 := by
      split
      · exact ((safeFinish e a).skip 24).read 23 (rowRead he hi (by omega) (by omega))
      · exact miss.raise (by decide)
    exact ((endp.skip 22).skip 21).read 20 (rowRead he hi (by omega) (by omega))
  have check (i : Nat) (hi : i < a.count) (len : keyLen m a i = a.len)
      {l : List Event} {fuel : Nat} (next : Safe e a l fuel) (j : Nat) (hj : j ≤ a.len) :
      Safe e a (checkLog e m a i l j) (fuel+9+9*j) := by
    induction j with
    | zero => exact ((sel i hi).skip 11).raise (by omega)
    | succ j ih =>
      have endp : Safe e a (if hit m a i j then quiet e 19 :: checkLog e m a i l j else l)
          (fuel+9+9*j+1) := by
        split
        · exact (ih (by omega)).skip 19
        · exact next.raise (by omega)
      have x := (((endp.skip 18).skip 17).read 16 (queryRead he (by omega : j < a.len))).skip 15
      have y := x.read 14 (keyRead he hi (by omega : j < keyLen m a i))
      exact (((y.skip 13).skip 12).skip 11).raise (by omega)
  have aux (i n : Nat) (fit : i+n = a.count) :
      Safe e a (scan e m a i n) (128*n+5) := by
    induction n generalizing i with
    | zero => exact miss.skip 4
    | succ n ih =>
      have hi : i < a.count := by omega
      have tail : Safe e a (advance e (scan e m a (i+1) n)) (128*n+5+3) :=
        (((ih (i+1) (by omega)).skip 27).skip 26).skip 25
      have front {l : List Event} {fuel : Nat} (r : Safe e a l fuel) :=
        (((r.skip 7).skip 6).read 5 (rowRead (n := 4) (p := row a i+4) he hi (by omega) (by omega))).skip 4
      rw [scan]
      split
      · rename_i len
        have x := ((check i hi len tail a.len (by omega)).skip 10).skip 9
        have y := x.read 8 (rowRead (n := 4) (p := row a i) he hi (by omega) (by omega))
        exact (front y).raise (by have := he.shortKey;omega)
      · exact (front tail).raise (by omega)
  have x := ((aux 0 a.count (by omega)).skip 3).read 2 (lengthRead he)
  exact ((x.skip 1).read 0 (pairsRead he)).raise (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨p,n,hp,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact hp j (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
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


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by


  have aux (i n : Nat) (fit : i+n = a.count) :
      scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp [scan,failLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have tail := ih (i+1) (by omega)
      have h := publicRow he (fun p read => hm p read (by simp [contract,spec])) (by omega : i < a.count)
      have check (len : keyLen m₁ a i = a.len) (j : Nat) (hj : j ≤ a.len) :
          checkLog e₁ m₁ a i (advance e₁ (scan e₁ m₁ a (i+1) n)) j =
          checkLog e₂ m₂ a i (advance e₂ (scan e₂ m₂ a (i+1) n)) j := by
        induction j with
        | zero =>
          simp only [checkLog,selected,h.kindEq,failLog,shortLog,quiet,readLog,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
        | succ j step =>
          rw [checkLog,checkLog,step (by omega)]
          simp only [advance,tail,h.cmp j (by omega) len,h.ptr,quiet,byteLog,pcAt,hp.1,hp.2.2.2.2.2.1]
      rw [scan,scan,← h.len]
      by_cases len : keyLen m₁ a i = a.len
      · rw [ite_eq_left len,ite_eq_left len,check len a.len (by omega)]
        simp only [quiet,shortLog,pcAt,hp.1,hp.2.2.2.2.2.1]
      · rw [ite_eq_right len,ite_eq_right len]
        simp only [advance,tail,quiet,shortLog,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,aux 0 a.count (by omega),readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeEnrPair.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 0, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 128 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.enr)).write 1 (addr sampleArgs.bytes)).write 2 (addr sampleArgs.query)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 128
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 128 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 128),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 128 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 128 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 128))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (intro i hi; change i < 0 at hi; omega) | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 128 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 3208) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 0) ∨ (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 16) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.NodeEnrPair
