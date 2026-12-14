import LanternReference.GetMaxPayloadGasLimit
import LanternReference.DbInsert
import LanternModels.ARM64.lantern_db_insertImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.DbInsert

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbInsert
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 5*a.count+12

abbrev words := lantern_db_insert.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private abbrev cell := AddrMode.RegOffset (r 9) (r 11) .UXTX 3
private abbrev inspectCell : Instr := .ldr .W64 .X64 false (r 12) cell
private abbrev publish : Instr := .str .X64 (r 12) cell
private abbrev maskOp : Instr := .logicalShift .W64 .AND (r 11) (r 11) (r 10) .LSL 0

def instrs : Array Instr :=
  #[field 9 0 40, field 10 0 48, regOp .ADD (r 9) (r 0) (r 9), immOp .SUB 10 10 1,
    field 11 1 0, maskOp, inspectCell, .cbz .W64 false (r 12) 16,
    immOp .ADD 11 11 1, maskOp, .b (-16), field 12 2 0, publish, movZ 0 0, retInst]

theorem decoded (i : Fin 15) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 60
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 15} (pc : s.pc = pcAt e i.val) :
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


private abbrev ptr (s : State) := get s 9 + (get s 11 <<< 3)

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (ptr s) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (ptr s) (get s 12))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 9#5) + (s.readReg64 (.gpr 11#5) <<< 3)) 8 = true at hc
  simp [Program.evalInst, publish, cell, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, extendVal, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem inspectStep (p : Program) (s : State)
    (hc : s.mem.canRead (ptr s) 8 = true) :
    p.evalInst inspectCell s = (put s 12 (s.mem.read64 (ptr s))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 9#5) + (s.readReg64 (.gpr 11#5) <<< 3)) 8 = true at hc
  simp [Program.evalInst, inspectCell, cell, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, extendVal, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

private theorem andStep (p : Program) (s : State) :
    p.evalInst maskOp s = (put s 11 (get s 11 &&& get s 10)).advancePC := by
  simp [Program.evalInst,maskOp,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 60 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 60 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 15}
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
  right : get s 1 = addr a.root
  out : get s 2 = addr a.value
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def finishLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [readLog e 11 a.value,⟨pcAt e 12,e.state.sp,[⟨true,addr (dest m a),8⟩],none⟩, quiet e 13, quiet e 14]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 (dest m a) (u64At m a.value) ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 11 11 1) s = (put s 11 (get s 11 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]



private theorem advance {e : Env} {s : State} {i : Nat} {a : Args}
    (h : Ready e a i s) (d : Nat) (hd : 9 ≤ d ∧ d ≤ 12) (v : BitVec 64) :
    Ready e a (i+1) (put s d v).advancePC := by
  refine ⟨advancePcAt (s := put s d v) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
  · rcases (show d=9 ∨ d=10 ∨ d=11 ∨ d=12 by omega) with rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) only [getNext,getPutOther,h.right]
  · rcases (show d=9 ∨ d=10 ∨ d=11 ∨ d=12 by omega) with rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) only [getNext,getPutOther,h.out]
  · intro j lo up
    simp only [getNext,getPutOther _ _ _ _ (apartReg lo up (show d < 18 by omega)),h.saved j lo up]

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (hi : i < 15) (op : instrs[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    Fragment e s (put s dst (addr (u64At m p))).advancePC (readLog e i p) := by
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc,h.mem]
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
  all_goals simp only [op]
  · rfl
  · rfl
  · rw [loadField _ _ _ _ _ perm,loc,h.mem,uintRead e ha]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (hs : Ready e a 11 s)
    (atDest : ptr s = addr (dest m a)) : Runs e m a s (finishLog e m a) := by
  let n := u64At m a.value
  have bound := SeenSize.u64At_lt m a.value
  let b := (put s 12 (addr n)).advancePC
  have first : Fragment e s b (readLog e 11 a.value) :=
    readStep ha hs 12 2 0 a.value (by decide) rfl (by rw [hs.out];exact BitVec.add_zero _)
      (fun _ hj => Or.inr (Or.inr (Or.inl (addr_within_sub he.valueFit (by decide : 0+8 ≤ 8) hj))))
  have h : Ready e a 12 b := advance hs 12 (by decide) _
  have out : ptr b = addr (dest m a) := by
    simp (config := {decide := true}) only [b,ptr,getNext,getPutOther]
    exact atDest
  have index : get b 12 = addr n := by simp (config := {decide := true}) only [b,getNext,getPutSame]
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr (dest m a)) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.destFit val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 13 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr (dest m a)) val)) pb
  have pd : d.pc = pcAt e 14 := advancePcAt (s := put c 0 0) pc
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (ptr b) 8 = true := by
      rw [out,show b.mem = e.state.mem from h.mem]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _
        (addr_within_sub he.destFit (by decide : 0 + 8 ≤ 8) hj)).2)
    rw [storeStep _ _ perm,out,show b.mem = e.state.mem from h.mem,
      index]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨14,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 14 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 12,e.state.sp,[⟨true,addr (dest m a),8⟩],none⟩ := by
    apply one (s := b) (i := ⟨12,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        out,rfl⟩
  have third : Fragment e c d (quiet e 13) :=
    one (s := c) (i := ⟨13,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,first _ _ (second _ _ (third _ _ done)),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  · have value : val.toNat = u64At m a.value := Nat.mod_eq_of_lt bound
    rw [← value]
    exact ⟨val.isLt,readLE_write64 e.state.mem (dest m a) val he.destFit⟩
  · intro q hq
    change (e.state.mem.write64 (addr (dest m a)) val).read8 q = _
    rw [read8_write64_outside _ _ he.destFit _ _ hq,ha.2.memory]

private theorem subtract (p : Program) (s : State) :
    p.evalInst (immOp .SUB 10 10 1) s = (put s 10 (get s 10 - 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg]
  have h := subResult (s.readReg64 (r 10)) (1 : BitVec 64)
  change (AddWithCarry64 _ 18446744073709551614#64 true).1 = _ at h
  rw [h]
  rfl

private theorem checkZero (p : Program) (s : State) (offset : BitVec 64) :
    p.evalInst (.cbz .W64 false (r 12) offset) s =
      if get s 12 = 0 then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]


def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | j, 0 => readLog e 6 (slot a (probe m a j)) :: quiet e 7 :: finishLog e m a
  | j, n+1 => readLog e 6 (slot a (probe m a j)) :: quiet e 7 :: quiet e 8 :: quiet e 9 ::
      quiet e 10 :: scan e m a (j+1) n

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.db+40) :: readLog e 1 (a.db+48) :: quiet e 2 :: quiet e 3 ::
    readLog e 4 a.root :: quiet e 5 :: scan e m a 0 (steps m a)

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (j n : Nat) :=
  ∀ s, Ready e a 6 s → get s 9 = addr (table a) → get s 10 = addr a.count - 1 →
    get s 11 = addr (probe m a j) → Runs e m a s (scan e m a j n)

private theorem goBack {e : Env} {a : Args} {t : State} (h : Ready e a 10 t) :
    ∀ off : BitVec 64, addr (4*10) + off = addr (4*6) → Ready e a 6 (t.setPC (t.pc+off)) := by
  intro off jump
  exact ⟨pcForward h.pc off jump,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩

private theorem resume {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (j l : Nat)
    (next : Chain e m a (j+1) l) (c : State) (C : Ready e a 8 c)
    (base : get c 9 = addr (table a)) (mask : get c 10 = addr a.count - 1)
    (ix : get c 11 = addr (probe m a j)) :
    Runs e m a c (quiet e 8 :: quiet e 9 :: quiet e 10 :: scan e m a (j+1) l) := by
  let d := (put c 11 (get c 11+1)).advancePC
  let t := (put d 11 (get d 11 &&& get d 10)).advancePC
  let r6 := t.setPC (t.pc+(-16))
  have D : Ready e a 9 d := advance C 11 (by decide) _
  have T : Ready e a 10 t := advance D 11 (by decide) _
  have w8 : Fragment e c d (quiet e 8) :=
    one (s := c) (i := ⟨8,by decide⟩) ha.1 (C.mem.symm ▸ ha.2.loaded) C.running C.pc rfl rfl (bump _ _)
      (Event.mk.injEq .. |>.mpr ⟨C.pc,C.sp,rfl,rfl⟩)
  have w9 : Fragment e d t (quiet e 9) :=
    one (s := d) (i := ⟨9,by decide⟩) ha.1 (D.mem.symm ▸ ha.2.loaded) D.running D.pc rfl rfl (andStep _ _)
      (Event.mk.injEq .. |>.mpr ⟨D.pc,D.sp,rfl,rfl⟩)
  have w10 : Fragment e t r6 (quiet e 10) :=
    one (s := t) (i := ⟨10,by decide⟩) ha.1 (T.mem.symm ▸ ha.2.loaded) T.running T.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨T.pc,T.sp,rfl,rfl⟩)
  have R : Ready e a 6 r6 :=
    goBack T (-16) (by decide)
  have base' : get r6 9 = addr (table a) := by
    simp (config := {decide := true}) only [r6,t,d,getPc,getNext,getPutOther,base]
  have mask' : get r6 10 = addr a.count - 1 := by
    simp (config := {decide := true}) only [r6,t,d,getPc,getNext,getPutOther,mask]
  have ix' : get r6 11 = addr (probe m a (j+1)) := by
    simp (config := {decide := true}) only [r6,t,d,getPc,getNext,getPutOther,getPutSame,mask,ix,he.next]
  obtain ⟨f,w,post⟩ := next r6 R base' mask' ix'
  exact ⟨f,w8 _ _ (w9 _ _ (w10 _ _ w)),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n j : Nat) (fit : j+n = steps m a) :
    Chain e m a j n := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    intro s h base mask ix
    let q := slot a (probe m a j)
    have loc : ptr s = addr q := by rw [ptr,base,ix,slot_eq]
    let b := (put s 12 (addr (u64At m q))).advancePC
    have B : Ready e a 7 b := advance h 12 (by decide) _
    have read : e.prog.evalInst inspectCell s = b := by
      have perm : s.mem.canRead (ptr s) 8 = true := by
        rw [loc,h.mem]
        exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (he.slotWithin j _
          (addr_within_sub (he.slotFit (he.probeLt j)) (by decide : 0+8 ≤ 8) hj)))
      rw [inspectStep _ _ perm,loc,h.mem,uintRead e ha]
    have w6 : Fragment e s b (readLog e 6 q) := by
      apply one (i := ⟨6,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl read
      exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
    let c := e.prog.evalInst (.cbz .W64 false (r 12) 16) b
    have w7 : Fragment e b c (quiet e 7) :=
      one (s := b) (i := ⟨7,by decide⟩) ha.1 (B.mem.symm ▸ ha.2.loaded) B.running B.pc rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
    have test : get b 12 = 0 ↔ j = steps m a := by
      simp (config := {decide := true}) only [b,getNext,getPutSame]
      exact he.wordZero (by omega)
    cases n with
    | zero =>
      have jump : c = b.setPC (b.pc+16) := by unfold c; rw [checkZero,ite_eq_left (test.mpr (by omega))]
      have C : Ready e a 11 c := by
        rw [jump]
        exact ⟨pcForward B.pc 16 (by decide),B.running,B.mem,B.sp,B.fp,B.right,B.out,B.saved⟩
      have addrC : ptr c = addr (dest m a) := by
        rw [jump]
        simp (config := {decide := true}) only [ptr,b,getPc,getNext,getPutOther,base,ix,slot_eq]
        rw [show j = steps m a by omega]
        rfl
      obtain ⟨f,w,post⟩ := finish he ha c C addrC
      exact ⟨f,w6 _ _ (w7 _ _ w),post⟩
    | succ l =>
      have fall : c = b.advancePC := by unfold c; rw [checkZero,ite_eq_right (fun z => by have := test.mp z;omega)]
      have C : Ready e a 8 c := by
        rw [fall]
        exact ⟨advancePcAt B.pc,B.running,B.mem,B.sp,B.fp,B.right,B.out,B.saved⟩
      obtain ⟨f,w,post⟩ := resume he ha j l (ih l (by omega) (j+1) (by omega)) c C
        (by simp (config := {decide := true}) only [fall,b,getNext,getPutOther,base])
        (by simp (config := {decide := true}) only [fall,b,getNext,getPutOther,mask])
        (by simp (config := {decide := true}) only [fall,b,getNext,getPutOther,ix])
      exact ⟨f,w6 _ _ (w7 _ _ w),post⟩


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have db : get s0 0 = addr a.db := ha.2.argRegs 0 (by simp [argsList])
  have H0 : Ready e a 0 s0 :=
    ⟨pc,ha.2.running,rfl,rfl,rfl,ha.2.argRegs 1 (by simp [argsList]),
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  let s1 := (put s0 9 (addr (u64At m (a.db+40)))).advancePC
  have w0 : Fragment e s0 s1 (readLog e 0 (a.db+40)) :=
    readStep ha H0 9 0 40 (a.db+40) (by decide) rfl
      (by rw [db];exact (BitVec.ofNat_add ..).symm)
      (fun _ hj => Or.inl (addr_within_sub he.headFit (by decide : 0+8 ≤ 16) hj))
  have H1 : Ready e a 1 s1 := advance H0 9 (by decide) _
  have db1 : get s1 0 = addr a.db := by
    simp (config := {decide := true}) only [s1,getNext,getPutOther,db]
  let s2 := (put s1 10 (addr (u64At m (a.db+48)))).advancePC
  have w1 : Fragment e s1 s2 (readLog e 1 (a.db+48)) :=
    readStep ha H1 10 0 48 (a.db+48) (by decide) rfl
      (by rw [db1];exact (BitVec.ofNat_add ..).symm)
      (fun _ hj => Or.inl (addr_within_sub he.headFit (by decide : 8+8 ≤ 16) hj))
  have H2 : Ready e a 2 s2 := advance H1 10 (by decide) _
  let s3 := (put s2 9 (get s2 0 + get s2 9)).advancePC
  have w2 : Fragment e s2 s3 (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) ha.1 ha.2.loaded ha.2.running H2.pc rfl rfl
      (addRegStep _ _ 9 0 9) (Event.mk.injEq .. |>.mpr ⟨H2.pc,rfl,rfl,rfl⟩)
  have H3 : Ready e a 3 s3 := advance H2 9 (by decide) _
  let s4 := (put s3 10 (get s3 10 - 1)).advancePC
  have w3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 ha.2.loaded ha.2.running H3.pc rfl rfl
      (subtract _ _) (Event.mk.injEq .. |>.mpr ⟨H3.pc,rfl,rfl,rfl⟩)
  have H4 : Ready e a 4 s4 := advance H3 10 (by decide) _
  let s5 := (put s4 11 (addr (u64At m a.root))).advancePC
  have w4 : Fragment e s4 s5 (readLog e 4 a.root) :=
    readStep ha H4 11 1 0 a.root (by decide) rfl (by rw [H4.right];exact BitVec.add_zero _)
      (fun _ hj => Or.inr (Or.inl (addr_within_sub he.rootWord (by decide : 0+8 ≤ 8) hj)))
  have H5 : Ready e a 5 s5 := advance H4 11 (by decide) _
  let s6 := (put s5 11 (get s5 11 &&& get s5 10)).advancePC
  have w5 : Fragment e s5 s6 (quiet e 5) :=
    one (s := s5) (i := ⟨5,by decide⟩) ha.1 ha.2.loaded ha.2.running H5.pc rfl rfl
      (andStep _ _) (Event.mk.injEq .. |>.mpr ⟨H5.pc,rfl,rfl,rfl⟩)
  have H6 : Ready e a 6 s6 := advance H5 11 (by decide) _
  have base : get s6 9 = addr (table a) := by
    simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,he.rootsEq,db]
    exact (BitVec.ofNat_add ..).symm
  have mask : get s6 10 = addr a.count - 1 := by
    simp (config := {decide := true}) only [s6,s5,s4,s3,s2,getNext,getPutOther,getPutSame,he.countEq]
  have ix : get s6 11 = addr (probe m a 0) := by
    simp (config := {decide := true}) only [s6,s5,s4,s3,s2,getNext,getPutOther,getPutSame,he.countEq,he.first]
  obtain ⟨f,w,post⟩ := loop he ha (steps m a) 0 (Nat.zero_add _) s6 H6 base mask ix
  exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ w))))),post⟩


private def permitted (m : Lantern.Reference.Memory) (a : Args) (x : DataAccess) : Prop :=
  ∀ j, j < x.bytes → if x.write then Within (dest m a) 8 (x.address + addr j)
    else Readable a (x.address + addr j)

private structure Safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    permitted m a x
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, permitted m a x) :
    Safe e m a (⟨pcAt e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i : Nat) : Safe e m a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)



private theorem Safe.read {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i p : Nat) (ok : ∀ j, j < 8 → Readable a (addr p + addr j)) :
    Safe e m a (readLog e i p :: l) (fuel+1) := by
  apply h.add i [⟨false,addr p,8⟩]
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ok

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e m a (footprint e m a) (stepBound m a) := by
  have nil : Safe e m a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have written := ((nil.skip 14).skip 13).add 12 [⟨true,addr (dest m a),8⟩] (by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    intro j hj
    exact addr_within_sub he.destFit (by decide : 0+8 ≤ 8) hj)
  have tail : Safe e m a (finishLog e m a) 4 := written.read 11 a.value
    (fun _ hj => Or.inr (Or.inr (Or.inl (addr_within_sub he.valueFit (by decide : 0+8 ≤ 8) hj))))
  have probeRead (i j : Nat) (hj : j < 8) : Readable a (addr (slot a (probe m a i)) + addr j) :=
    he.slotWithin i _ (addr_within_sub (he.slotFit (he.probeLt i)) (by decide : 0+8 ≤ 8) hj)
  have aux (n i : Nat) : Safe e m a (scan e m a i n) (5*n+6) := by
    induction n generalizing i with
    | zero => exact (tail.skip 7).read 6 _ (probeRead i)
    | succ n ih =>
      rw [scan,show 5*(n+1)+6 = 5*n+6+5 by omega]
      exact (((((ih (i+1)).skip 10).skip 9).skip 8).skip 7).read 6 _ (probeRead i)
  have b := ((aux (steps m a) 0).skip 5).read 4 a.root
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.rootWord (by decide : 0+8 ≤ 8) hj)))
  have c := ((b.skip 3).skip 2).read 1 (a.db+48)
    (fun _ hj => Or.inl (addr_within_sub he.headFit (by decide : 8+8 ≤ 16) hj))
  have done := c.read 0 (a.db+40)
    (fun _ hj => Or.inl (addr_within_sub he.headFit (by decide : 0+8 ≤ 16) hj))
  exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by unfold stepBound;have := he.stepsSpec.1;omega)⟩

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e m a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact hs.accesses x hx j (List.mem_range.mp hj)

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
  have post : result m a (get f 0).toNat f.mem.read8 := by
    rw [status]
    exact Entry.writeResult he out.2
  refine ⟨⟨post, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun hn _ _ => (hn status).elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  obtain ⟨same,size⟩ := positionsAgree he hm
  have d : dest m₁ a = dest m₂ a := by rw [dest,dest,same,size]
  have aux (n i : Nat) : scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,readLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1,same,d]
    | succ n ih =>
      rw [scan,scan,ih]
      simp only [readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1,same]
  simp only [footprint,size,aux,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.DbInsert.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2100000, 72, 64, 1⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q.toNat = 0x2000060 then 64 else if q.toNat = 0x2000068 ∨ q.toNat = 0x2100000 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 60 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.db)).write 1 (addr sampleArgs.root)).write 2 (addr sampleArgs.value)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 60
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 60 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 60),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 60 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 60 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 60))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | exact ⟨0,rfl⟩ | exact ⟨0,by decide,rfl⟩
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
      change 0x2000078 ≤ q.toNat ∧ q.toNat < 0x2000078 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 60 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Readable sampleArgs q at hq
      simp only [Readable,sampleArgs,Within,table] at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2000078 ≤ q.toNat ∧ q.toNat < 0x2000078 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.DbInsert
