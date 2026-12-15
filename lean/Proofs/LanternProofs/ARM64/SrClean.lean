import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SrClean
import LanternModels.ARM64.lantern_sr_cleanImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.SrClean

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SrClean
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 8*a.leaves + 8*bitmapWords a.leaves + 18

abbrev words := lantern_sr_clean.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
private abbrev cmpOne : Instr := .addSubImm .W64 .SUBS .xzr (r 9) 1 false

def instrs : Array Instr :=
  #[field 9 0 0, movZ 10 0, cmpOne, .bCond .LS 28, immOp .ADD 11 9 63,
    lsr 11 11 6, regOp .ADD (r 10) (r 10) (r 11), immOp .ADD 9 9 1, lsr 9 9 1,
    .b (-28),regOp .ADD (r 10) (r 10) (r 9),publish .xzr 1 0,publish .xzr 2 0,
    .cbz .W64 false (r 10) 20,publish .xzr 3 0,immOp .ADD 3 3 8,immOp .SUB 10 10 1,
    .b (-16),movZ 0 0,retInst]

theorem decoded (i : Fin 20) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 80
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 20} (pc : s.pc = pcAt e i.val) :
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

private theorem storeStep (p : Program) (s : State) (src : Reg) (base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (publish src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (s.readReg64 src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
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
  have hsize : e.prog.code.length = 80 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 80 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 20}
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


def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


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

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 9 9 1) s = (put s 9 (get s 9 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩


def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

private structure Writing (e : Env) (a : Args) (n : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e n
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  loaded : e.prog.CodeLoaded s.mem
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true

private theorem store {e : Env} {s : State} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {i : Nat} (h : Writing e a i s)
    (src : Reg) (base off p v : Nat) (hi : i < 20)
    (ins : instrs[i]! = publish src base (addr off))
    (loc : get s base + addr off = addr p) (val : s.readReg64 src = addr v)
    (hf : Fits p 8) (hv : v < 2^64) (allow : ∀ q, Within p 8 q → Writable a q) :
    let u := (s.setMem (s.mem.write64 (addr p) (addr v))).advancePC
    Fragment e s u (writeLog e i p) ∧ Writing e a (i+1) u ∧
      Write s.mem.read8 p v u.mem.read8 := by
  intro u
  have hw : s.mem.canWrite (get s base + addr off) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (allow _
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  refine ⟨?_,⟨advancePcAt (s := s.setMem _) h.pc,h.running,h.sp,h.fp,h.saved,?_,?_⟩,?_⟩
  · apply one (s := s) (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals simp only [ins]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ hw,loc,val]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
  · exact codeAfterStore ha.1 hf (addr v) (fun p hp => ha.2.dataApart p (allow p hp)) h.loaded
  · intro q hq
    change (s.mem.write64 (addr p) (addr v)).canWrite q 1 = true
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hq
  · exact ⟨⟨hv,(readLE_write64 s.mem p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,
      read8_write64_outside s.mem p hf (addr v)⟩

private theorem close {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {b : State} {k : Nat} (h : Writing e a k b)
    (v : BitVec 16) (ok : Post m a v.toNat b.mem.read8)
    (lim : k+1 < 20) (ins : instrs[k]! = movZ 0 v) (retI : instrs[k+1]! = retInst) :
    Runs e m a b [quiet e k, quiet e (k+1)] := by
  let d := (put b 0 (v.zeroExtend 64)).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (k+1) := advancePcAt (s := put b 0 _) h.pc
  have start : Fragment e b d (quiet e k) := by
    apply one (s := b) (i := ⟨k,by omega⟩) ha.1 h.loaded h.running h.pc
    all_goals simp only [ins]
    · rfl
    · rfl
    · exact movZStep e.prog b 0 v
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get d j = get e.state j := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved j lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨k+1,lim⟩) ha.1 h.loaded pd
  simp only [retI] at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e (k+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done
  refine ⟨f,start _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have hv : (v.zeroExtend 64).toNat = v.toNat := by bv_omega
    rw [hv]
    exact ok


def clearLog (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => [quiet e 13,quiet e 18,quiet e 19]
  | j, n+1 =>
    quiet e 13 :: writeLog e 14 (atWord a j) :: quiet e 15 :: quiet e 16 :: quiet e 17 ::
    clearLog e a (j+1) n

def levels (e : Env) (a : Args) (n : Nat) : List Event :=
  quiet e 2 :: quiet e 3 ::
    (if n < 2 then quiet e 10 :: writeLog e 11 a.count :: writeLog e 12 a.old ::
       clearLog e a 0 (bitmapWords a.leaves)
     else quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: quiet e 8 :: quiet e 9 ::
       levels e a ((n+1)/2))
termination_by n
decreasing_by omega

def footprint (e : Env) (a : Args) :=
  readLog e 0 a.capacity :: quiet e 1 :: levels e a a.leaves

private theorem dec (p : Program) (s : State) :
    p.evalInst (immOp .SUB 10 10 1) s = (put s 10 (get s 10 - 1)).advancePC := by
  change (put s 10 (AddWithCarry64 (get s 10) (~~~(1#64)) true).1).advancePC = _
  rw [subResult];rfl

private theorem moveWord (p : Program) (s : State) :
    p.evalInst (immOp .ADD 3 3 8) s = (put s 3 (get s 3 + 8)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]

private theorem clear (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) (n j : Nat) (total : j+n = bitmapWords a.leaves)
    (s : State) (h : Writing e a 13 s) (len : get s 10 = addr n) (ptr : get s 3 = addr (atWord a j))
    (cleared : Cleared m a j s.mem.read8) :
    Runs e m a s (clearLog e a j n) := by
  induction n generalizing j s with
  | _ =>
    have step : Fragment e s (e.prog.evalInst (.cbz .W64 false (r 10) 20) s) (quiet e 13) :=
      one (s := s) (i := ⟨13,by decide⟩) ha.1 h.loaded h.running h.pc rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
    have bound := wordBound he
    rw [clearLog]
    first
    | (have zero : e.prog.evalInst (.cbz .W64 false (r 10) 20) s = s.setPC (s.pc+20) := by
         change (if get s 10 == 0 then _ else _) = _
         rw [len];rfl
       rw [zero] at step
       have T : Writing e a 18 (s.setPC (s.pc+20)) :=
         ⟨pcForward h.pc 20 (by decide),h.running,h.sp,h.fp,h.saved,h.loaded,h.write⟩
       rw [Nat.add_zero] at total
       rw [total] at cleared
       obtain ⟨f,walk,post⟩ := close ha T 0 ⟨cleared.done he,cleared.frame⟩ (by decide) rfl rfl
       exact ⟨f,step _ _ walk,post⟩)
    | (rename_i k ih
       have nz : addr (k+1) ≠ 0 := by
         intro eq
         have := congrArg BitVec.toNat eq
         rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
         change k+1 = 0 at this
         omega
       have skip : e.prog.evalInst (.cbz .W64 false (r 10) 20) s = s.advancePC := by
         change (if get s 10 == 0 then _ else _) = _
         simp only [len,beq_iff_eq,nz,ite_false]
       rw [skip] at step
       have B : Writing e a 14 s.advancePC :=
         ⟨advancePcAt h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.write⟩
       have lt : j < bitmapWords a.leaves := by omega
       obtain ⟨write,C,w⟩ := store ha B .xzr 3 0 (atWord a j) 0 (by decide) rfl
         ((BitVec.add_zero _).trans ptr) rfl (fitsWord he lt) (by decide) (allowWord lt)
       let c := (s.advancePC.setMem (s.mem.write64 (addr (atWord a j)) 0)).advancePC
       let d := (put c 3 (addr (atWord a (j+1)))).advancePC
       let b := (put d 10 (addr k)).advancePC
       let t := b.setPC (b.pc+(-16))
       have pc : c.pc = pcAt e 15 := C.pc
       have inc : e.prog.evalInst (immOp .ADD 3 3 8) c = d := by
         rw [moveWord,show get c 3 = _ from ptr,show (8 : BitVec 64) = addr 8 from rfl,← BitVec.ofNat_add,atNext]
       have pd : d.pc = pcAt e 16 := advancePcAt (s := put c 3 _) pc
       have sub : e.prog.evalInst (immOp .SUB 10 10 1) d = b := by
         have l : get d 10 = addr (k+1) := by
           simp (config := {decide := true}) only [d,getNext,getPutOther];exact len
         rw [dec,l,show addr (k+1) = addr k+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
       have pb : b.pc = pcAt e 17 := advancePcAt (s := put d 10 _) pd
       have mv : Fragment e c d (quiet e 15) :=
         one (s := c) (i := ⟨15,by decide⟩) ha.1 C.loaded h.running pc rfl rfl inc
           (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
       have subStep : Fragment e d b (quiet e 16) :=
         one (s := d) (i := ⟨16,by decide⟩) ha.1 C.loaded h.running pd rfl rfl sub
           (Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩)
       have back : Fragment e b t (quiet e 17) :=
         one (s := b) (t := t) (i := ⟨17,by decide⟩) ha.1 C.loaded h.running pb rfl rfl rfl
           (Event.mk.injEq .. |>.mpr ⟨pb,h.sp,rfl,rfl⟩)
       have T : Writing e a 13 t := by
         refine ⟨pcForward pb (-16) (by decide),h.running,h.sp,h.fp,?_,C.loaded,C.write⟩
         intro r lo hi
         simp only [t,b,d,getPc,getNext,getPutOther _ _ _ _ (apartReg lo hi (by decide : 10 < 18)),
           getPutOther _ _ _ _ (apartReg lo hi (by decide : 3 < 18))]
         exact C.saved _ lo hi
       obtain ⟨f,walk,post⟩ := ih (j+1) (by omega) t T
         (by simp (config := {decide := true}) only [t,b,getPc,getNext,getPutSame])
         (by simp (config := {decide := true}) only [t,b,d,getPc,getNext,getPutOther,getPutSame])
         (cleared.next he lt w)
       exact ⟨f,step _ _ (write _ _ (mv _ _ (subStep _ _ (back _ _ walk)))),post⟩)


private theorem cond (n : Nat) (lt : n < 2^64) :
    ConditionHolds .LS (AddWithCarry64 (addr n) (~~~(1#64)) true).2 = decide (n < 2) := by
  simp only [ConditionHolds,subC,subZ]
  have nat : (addr n).toNat = n := Nat.mod_eq_of_lt lt
  apply Bool.eq_iff_iff.mpr
  have eq (x : BitVec 64) : x - 1#64 = 0 ↔ x.toNat = 1 := by bv_omega
  simp only [Bool.or_eq_true,Bool.not_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,beq_iff_eq,eq,nat,show (1#64).toNat = 1 from rfl]
  have val : (addr n - 1#64 == 0) = decide (n = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,eq,nat,decide_eq_true_eq]
  rw [val]
  by_cases h : 1 ≤ n <;> by_cases k : n = 1 <;> simp [h,k] <;> omega

private theorem addConst (p : Program) (s : State) (dst src : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD dst src v) s =
      (put s dst (get s src + v.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]

private theorem reset {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (s : State) (h : Writing e a 10 s)
    (mem : s.mem.read8 = m) (count : get s 1 = addr a.count) (old : get s 2 = addr a.old)
    (ptr : get s 3 = addr a.dirty) (sum : get s 10 + get s 9 = addr (bitmapWords a.leaves)) :
    Runs e m a s (quiet e 10 :: writeLog e 11 a.count :: writeLog e 12 a.old ::
      clearLog e a 0 (bitmapWords a.leaves)) := by
  let b := (put s 10 (addr (bitmapWords a.leaves))).advancePC
  have add : Fragment e s b (quiet e 10) :=
    one (s := s) (i := ⟨10,by decide⟩) ha.1 h.loaded h.running h.pc rfl rfl
      ((addRegStep e.prog s 10 10 9).trans (by rw [sum])) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have B : Writing e a 11 b := by
    refine ⟨advancePcAt (s := put s 10 _) h.pc,h.running,h.sp,h.fp,?_,h.loaded,h.write⟩
    intro k lo hi
    simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo hi (by decide : 10 < 18)),h.saved k lo hi]
  have p : get b 1 = addr a.count := by simp (config := {decide := true}) only [b,getNext,getPutOther,count]
  have q : get b 2 = addr a.old := by simp (config := {decide := true}) only [b,getNext,getPutOther,old]
  obtain ⟨oneStep,C,w⟩ := store ha B .xzr 1 0 a.count 0 (by decide) rfl
    ((BitVec.add_zero _).trans p) rfl he.countFit (by decide) (fun _ hx => Or.inl hx)
  obtain ⟨twoStep,D,v⟩ := store ha C .xzr 2 0 a.old 0 (by decide) rfl
    ((BitVec.add_zero _).trans q) rfl he.oldFit (by decide) (fun _ hx => Or.inr (Or.inl hx))
  have last : get b 10 = addr (bitmapWords a.leaves) := by
    simp (config := {decide := true}) only [b,getNext,getPutSame]
  have loc : get b 3 = addr (atWord a 0) := by simp (config := {decide := true}) [b,getNext,getPutOther,ptr,atWord]
  have w' : Write m a.count 0 _ := mem ▸ (show Write s.mem.read8 a.count 0 _ from w)
  obtain ⟨f,walk,post⟩ := clear e m a ha he (bitmapWords a.leaves) 0 (Nat.zero_add _) _ D last loc (start he w' v)
  exact ⟨f,add _ _ (oneStep _ _ (twoStep _ _ walk)),post⟩


private theorem visit {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (n acc : Nat) (le : n ≤ a.leaves)
    (total : acc + bitmapWords n = bitmapWords a.leaves)
    (s : State) (h : Writing e a 2 s) (mem : s.mem.read8 = m)
    (count : get s 1 = addr a.count) (old : get s 2 = addr a.old) (ptr : get s 3 = addr a.dirty)
    (cur : get s 9 = addr n) (sum : get s 10 = addr acc) :
    Runs e m a s (levels e a n) := by
  induction n using Nat.strongRecOn generalizing acc s with
  | ind n ih =>
  have bound := leafBound he
  let b := (s.setPState (AddWithCarry64 (addr n) (~~~(1#64)) true).2).advancePC
  have cmp : e.prog.evalInst cmpOne s = b := by
    unfold b;rw [← cur];rfl
  have pb : b.pc = pcAt e 3 := advancePcAt (s := s.setPState _) h.pc
  have first : Fragment e s b (quiet e 2) :=
    one (s := s) (i := ⟨2,by decide⟩) ha.1 h.loaded h.running h.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have second : Fragment e b (e.prog.evalInst (.bCond .LS 28) b) (quiet e 3) :=
    one (s := b) (i := ⟨3,by decide⟩) ha.1 h.loaded h.running pb rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pb,h.sp,rfl,rfl⟩)
  have jump : e.prog.evalInst (.bCond .LS 28) b =
      if n < 2 then b.setPC (b.pc+28) else b.advancePC := by
    change (if ConditionHolds .LS (AddWithCarry64 (addr n) (~~~(1#64)) true).2 then _ else _) = _
    simp only [cond n (by omega),decide_eq_true_eq]
  rw [jump] at second
  rw [levels]
  by_cases small : n < 2
  · rw [ite_eq_left small] at second ⊢
    have H : Writing e a 10 (b.setPC (b.pc+28)) :=
      ⟨pcForward pb 28 (by decide),h.running,h.sp,h.fp,h.saved,h.loaded,h.write⟩
    rw [lastLevel n small] at total
    have final : get s 10 + get s 9 = addr (bitmapWords a.leaves) := by
      rw [sum,cur,← BitVec.ofNat_add,total]
    obtain ⟨f,walk,post⟩ := reset ha he _ H mem count old ptr final
    exact ⟨f,first _ _ (second _ _ walk),post⟩
  · rw [ite_eq_right small] at second ⊢
    let c := b.advancePC
    have pc : c.pc = pcAt e 4 := advancePcAt pb
    let d := (put c 11 (addr (n+63))).advancePC
    have pd : d.pc = pcAt e 5 := advancePcAt (s := put c 11 _) pc
    have eq4 : e.prog.evalInst (immOp .ADD 11 9 63) c = d := by
      rw [addConst,show get c 9 = _ from cur];exact congrArg (fun x => (put c 11 x).advancePC) (BitVec.ofNat_add (n := 64) n 63).symm
    have step4 : Fragment e c d (quiet e 4) :=
      one (s := c) (i := ⟨4,by decide⟩) ha.1 h.loaded h.running pc rfl rfl eq4
        (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
    let f := (put d 11 (addr ((n+63)/64))).advancePC
    have pf : f.pc = pcAt e 6 := advancePcAt (s := put d 11 _) pd
    have eq5 : e.prog.evalInst (lsr 11 11 6) d = f := by
      rw [lsrStep _ _ _ _ _ (by decide)]
      change (put d 11 (get d 11 >>> 6)).advancePC = _
      rw [show get d 11 = addr (n+63) by simp (config := {decide := true}) only [d,getNext,getPutSame],shr _ _ (by omega)]
    have step5 : Fragment e d f (quiet e 5) :=
      one (s := d) (i := ⟨5,by decide⟩) ha.1 h.loaded h.running pd rfl rfl eq5
        (Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩)
    let g := (put f 10 (addr (acc+(n+63)/64))).advancePC
    have pg : g.pc = pcAt e 7 := advancePcAt (s := put f 10 _) pf
    have eq6 : e.prog.evalInst (regOp .ADD (r 10) (r 10) (r 11)) f = g := by
      rw [addRegStep,show get f 10 = addr acc by simp (config := {decide := true}) only [f,d,getNext,getPutOther];exact sum,
        show get f 11 = addr ((n+63)/64) by simp (config := {decide := true}) only [f,getNext,getPutSame],← BitVec.ofNat_add]
    have step6 : Fragment e f g (quiet e 6) :=
      one (s := f) (i := ⟨6,by decide⟩) ha.1 h.loaded h.running pf rfl rfl eq6
        (Event.mk.injEq .. |>.mpr ⟨pf,h.sp,rfl,rfl⟩)
    let j := (put g 9 (addr (n+1))).advancePC
    have pj : j.pc = pcAt e 8 := advancePcAt (s := put g 9 _) pg
    have eq7 : e.prog.evalInst (immOp .ADD 9 9 1) g = j := by
      rw [addConst,show get g 9 = addr n by simp (config := {decide := true}) only [g,f,d,getNext,getPutOther];exact cur]
      exact congrArg (fun x => (put g 9 x).advancePC) (BitVec.ofNat_add (n := 64) n 1).symm
    have step7 : Fragment e g j (quiet e 7) :=
      one (s := g) (i := ⟨7,by decide⟩) ha.1 h.loaded h.running pg rfl rfl eq7
        (Event.mk.injEq .. |>.mpr ⟨pg,h.sp,rfl,rfl⟩)
    let k := (put j 9 (addr ((n+1)/2))).advancePC
    have pk : k.pc = pcAt e 9 := advancePcAt (s := put j 9 _) pj
    have eq8 : e.prog.evalInst (lsr 9 9 1) j = k := by
      rw [lsrStep _ _ _ _ _ (by decide)]
      change (put j 9 (get j 9 >>> 1)).advancePC = _
      rw [show get j 9 = addr (n+1) by simp (config := {decide := true}) only [j,getNext,getPutSame],shr _ _ (by omega)]
    have step8 : Fragment e j k (quiet e 8) :=
      one (s := j) (i := ⟨8,by decide⟩) ha.1 h.loaded h.running pj rfl rfl eq8
        (Event.mk.injEq .. |>.mpr ⟨pj,h.sp,rfl,rfl⟩)

    let t := k.setPC (k.pc+(-28))
    have step9 : Fragment e k t (quiet e 9) :=
      one (s := k) (i := ⟨9,by decide⟩) ha.1 h.loaded h.running pk rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pk,h.sp,rfl,rfl⟩)
    have H : Writing e a 2 t := by
      refine ⟨pcForward pk (-28) (by decide),h.running,h.sp,h.fp,?_,h.loaded,h.write⟩
      intro r lo hi
      simp only [t,k,j,g,f,d,getPc,getNext,getPutOther _ _ _ _ (apartReg lo hi (by decide : 10 < 18)),
        getPutOther _ _ _ _ (apartReg lo hi (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo hi (by decide : 11 < 18))]
      exact h.saved _ lo hi
    rw [moreLevels n (by omega)] at total
    obtain ⟨z,walk,post⟩ := ih ((n+1)/2) (by omega) (acc+(n+63)/64) (by omega) (by omega) t H mem
      (by simp (config := {decide := true}) only [t,k,j,g,f,d,getPc,getNext,getPutOther];exact count)
      (by simp (config := {decide := true}) only [t,k,j,g,f,d,getPc,getNext,getPutOther];exact old)
      (by simp (config := {decide := true}) only [t,k,j,g,f,d,getPc,getNext,getPutOther];exact ptr)

      (by simp (config := {decide := true}) only [t,k,getPc,getNext,getPutSame])
      (by simp (config := {decide := true}) only [t,k,j,g,getPc,getNext,getPutOther,getPutSame])
    exact ⟨z,first _ _ (second _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ walk))))))),post⟩


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e a) := by

  let s := (put e.state 9 (addr a.leaves)).advancePC
  let b := (put s 10 0).advancePC
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have loc : get e.state 0 + addr 0 = addr a.capacity :=
    (BitVec.add_zero _).trans (ha.2.argRegs 0 (by simp [argsList]))
  have perm : e.state.mem.canRead (get e.state 0 + addr 0) 8 = true := by
    rw [loc]
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _
      (addr_within_sub he.capFit (by decide : 0+8 ≤ 8) hj))
  have read : e.prog.evalInst (field 9 0 (addr 0)) e.state = s := by
    rw [loadField _ _ _ _ _ perm,loc,uintRead e ha,he.capEq]
  have first : Fragment e e.state s (readLog e 0 a.capacity) :=
    one (s := e.state) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      read (Event.mk.injEq .. |>.mpr ⟨pc,rfl,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩)
  have ps : s.pc = pcAt e 1 := advancePcAt (s := put e.state 9 _) pc
  have second : Fragment e s b (quiet e 1) :=
    one (s := s) (i := ⟨1,by decide⟩) ha.1 ha.2.loaded ha.2.running ps rfl rfl
      (movZStep e.prog s 10 0) (Event.mk.injEq .. |>.mpr ⟨ps,rfl,rfl,rfl⟩)
  have ready : Writing e a 2 b := by
    refine ⟨advancePcAt (s := put s 10 _) ps,ha.2.running,rfl,rfl,?_,ha.2.loaded,fun p hp => (ha.2.writePerm p hp).2⟩
    intro r lo hi
    simp only [b,s,getNext,getPutOther _ _ _ _ (apartReg lo hi (by decide : 10 < 18)),
      getPutOther _ _ _ _ (apartReg lo hi (by decide : 9 < 18))]
  obtain ⟨f,walk,post⟩ := visit ha he a.leaves 0 (by omega) (Nat.zero_add _) b ready (funext ha.2.memory)
    (by simp (config := {decide := true}) only [b,s,getNext,getPutOther];exact ha.2.argRegs 1 (by simp [argsList]))
    (by simp (config := {decide := true}) only [b,s,getNext,getPutOther];exact ha.2.argRegs 2 (by simp [argsList]))
    (by simp (config := {decide := true}) only [b,s,getNext,getPutOther];exact ha.2.argRegs 3 (by simp [argsList]))

    (by simp (config := {decide := true}) only [b,s,getNext,getPutOther,getPutSame])
    (by simp (config := {decide := true}) only [b,getNext,getPutSame])
  exact ⟨f,first _ _ (second _ _ walk),post⟩


private inductive Allowed (a : Args) : DataAccess → Prop
  | capacity : Allowed a ⟨false,addr a.capacity,8⟩
  | count : Allowed a ⟨true,addr a.count,8⟩
  | old : Allowed a ⟨true,addr a.old,8⟩
  | dirty (j : Nat) (lt : j < bitmapWords a.leaves) : Allowed a ⟨true,addr (atWord a j),8⟩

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


private theorem Safe.weaken {e : Env} {a : Args} {l : List Event} {fuel n : Nat}
    (h : Safe e a l fuel) (le : fuel ≤ n) : Safe e a l n :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Allowed a ⟨false,addr p,8⟩) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => (List.mem_singleton.mp hx).symm ▸ ok)

private theorem Safe.write {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Allowed a ⟨true,addr p,8⟩) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => (List.mem_singleton.mp hx).symm ▸ ok)



private theorem safeClear (e : Env) (a : Args) (j n : Nat) (total : j+n = bitmapWords a.leaves) :
    Safe e a (clearLog e a j n) (5*n+3) := by
  induction n generalizing j with
  | zero =>
    have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
    exact ((nil.skip 19).skip 18).skip 13
  | succ n ih =>
    rw [clearLog]
    have next := ih (j+1) (by omega)
    exact (((((next.skip 17).skip 16).skip 15).write 14 _ (.dirty j (by omega))).skip 13).weaken (by omega)

private theorem safeLevels (e : Env) (a : Args) (n : Nat) :
    Safe e a (levels e a n) (8*n+8*bitmapWords a.leaves+14) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [levels]
    split
    · have endOK := safeClear e a 0 (bitmapWords a.leaves) (Nat.zero_add _)
      exact (((((endOK.write 12 _ .old).write 11 _ .count).skip 10).skip 3).skip 2).weaken (by omega)
    · have next := ih ((n+1)/2) (by omega)
      exact ((((((((next.skip 9).skip 8).skip 7).skip 6).skip 5).skip 4).skip 3).skip 2).weaken (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e a) (stepBound m a) :=
  (((safeLevels e a a.leaves).skip 1).read 0 _ .capacity).weaken (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  cases hs.accesses _ hx with
  | capacity => exact addr_within_sub he.capFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)
  | count => exact Or.inl (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  | old => exact Or.inr (Or.inl (addr_within_sub he.oldFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))
  | dirty j lt => exact allowWord lt _ (addr_within_sub (fitsWord he lt) (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e a = l at hs runOK
  obtain ⟨t,walk,retOk,post⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨post.1, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => post.2 q hq,
    fun bad => (bad post.1.1).elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ a = footprint e₂ a := by

  have clearSame (j n : Nat) : clearLog e₁ a j n = clearLog e₂ a j n := by
    induction n generalizing j with
    | zero => simp only [clearLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih => simp only [clearLog,quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1,ih]
  have levelsSame (n : Nat) : levels e₁ a n = levels e₂ a n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      conv => lhs;rw [levels]
      conv => rhs;rw [levels]
      split
      · simp only [quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.1,clearSame]
      · simp only [quiet,pcAt,hp.1,hp.2.2.2.2.2.1,ih ((n+1)/2) (by omega)]
  simp only [footprint,quiet,readLog,pcAt,hp.1,hp.2.2.2.2.2.1,levelsSame]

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
  generalize footprint e₁ a = l at hs same ⊢
  generalize footprint e₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.SrClean.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q.toNat = 0x2010000 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 80 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.capacity)).write 1 (addr sampleArgs.count)).write 2 (addr sampleArgs.old)).write 3 (addr sampleArgs.dirty)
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

private theorem noWords : extent sampleArgs = 0 := by
  change bitmapWords 0 * 8 = 0
  rw [lastLevel _ (by decide)]

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals try rw [noWords]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      unfold Writable at hq
      rw [noWords] at hq
      change (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) ∨ (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 0) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      unfold Writable at hq
      rw [noWords] at hq
      change (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) ∨ (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 0) at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.SrClean
