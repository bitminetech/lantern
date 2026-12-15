import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeNewBlock
import LanternModels.ARM64.lantern_node_new_blockImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeNewBlock

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeNewBlock
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 8*a.count+45

abbrev words := lantern_node_new_block.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

private def clearWord (off : BitVec 64) := Instr.str .X64 .xzr (.Offset (r 9) off)

def instrs : Array Instr :=
  #[field 9 0 64, regOp .ADD (r 9) (r 0) (r 9), field 10 0 72, movZ 11 0,
    regOp .SUBS .xzr (r 11) (r 10), .bCond .EQ 28,
    field 12 9 88, immOp .SUB 12 12 9, .cbz .W64 false (r 12) 24,
    immOp .ADD 9 9 248, immOp .ADD 11 11 1, .b (-28),
    immOp .ADD 10 10 1, publish 10 0 72,
    clearWord 0, clearWord 8, clearWord 16, clearWord 24, clearWord 32,
    clearWord 40, clearWord 48, clearWord 56, clearWord 64, clearWord 72,
    clearWord 80, clearWord 88, clearWord 96, clearWord 104, clearWord 112,
    clearWord 120, clearWord 128, clearWord 136, clearWord 144, clearWord 152,
    clearWord 160, clearWord 168, clearWord 176, clearWord 184, clearWord 192,
    clearWord 200, clearWord 208, clearWord 216, clearWord 224, clearWord 232,
    clearWord 240,
    publish 11 1 0, movZ 0 0, retInst]

theorem decoded (i : Fin 48) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 192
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 48} (pc : s.pc = pcAt e i.val) :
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


private theorem storeStep (p : Program) (s : State) (src base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (publish src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl


private theorem clearStep (p : Program) (s : State) (off : BitVec 64)
    (hc : s.mem.canWrite (get s 9 + off) 8 = true) :
    p.evalInst (clearWord off) s =
      (s.setMem (s.mem.write64 (get s 9 + off) 0)).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 9#5) + off) 8 = true at hc
  simp [Program.evalInst, clearWord, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 192 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 192 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 48}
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
  right : get s 0 = addr a.node
  out : get s 1 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def wr (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

def finishLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  [wr e 14 (dest m a+0),wr e 15 (dest m a+8),wr e 16 (dest m a+16),
   wr e 17 (dest m a+24),wr e 18 (dest m a+32),wr e 19 (dest m a+40),
   wr e 20 (dest m a+48),wr e 21 (dest m a+56),wr e 22 (dest m a+64),
   wr e 23 (dest m a+72),wr e 24 (dest m a+80),wr e 25 (dest m a+88),
   wr e 26 (dest m a+96),wr e 27 (dest m a+104),wr e 28 (dest m a+112),
   wr e 29 (dest m a+120),wr e 30 (dest m a+128),wr e 31 (dest m a+136),
   wr e 32 (dest m a+144),wr e 33 (dest m a+152),wr e 34 (dest m a+160),
   wr e 35 (dest m a+168),wr e 36 (dest m a+176),wr e 37 (dest m a+184),
   wr e 38 (dest m a+192),wr e 39 (dest m a+200),wr e 40 (dest m a+208),
   wr e 41 (dest m a+216),wr e 42 (dest m a+224),wr e 43 (dest m a+232),
   wr e 44 (dest m a+240),
   wr e 45 a.out,quiet e 46,quiet e 47]

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | i, 0 => quiet e 4 :: quiet e 5 :: (if i = a.count then quiet e 12 :: wr e 13 (countPtr a) :: finishLog e m a
      else readLog e 6 (statusPtr a i) :: quiet e 7 :: quiet e 8 :: finishLog e m a)
  | i, n+1 => quiet e 4 :: quiet e 5 :: readLog e 6 (statusPtr a i) :: quiet e 7 :: quiet e 8 ::
      quiet e 9 :: quiet e 10 :: quiet e 11 :: scan e m a (i+1) n

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 (a.node+64) :: quiet e 1 :: readLog e 2 (countPtr a) :: quiet e 3 :: scan e m a 0 (index m a)

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ result m a Status.OK f.mem.read8 ∧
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
    (dst base off p : Nat) (hi : i < 48) (op : instrs[i]! = field dst base (addr off))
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


private structure After (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  out : get s 1 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  code : e.prog.CodeLoaded s.mem
  write : ∀ q, Writable m a q → s.mem.canWrite q 1 = true

private theorem afterStart {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s) : After e m a i s :=
  ⟨h.pc,h.running,h.sp,h.fp,h.out,h.saved,h.mem.symm ▸ ha.2.loaded,
    fun q hw => by rw [h.mem];exact (ha.2.writePerm q hw).2⟩

private theorem write {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {s : State} (h : After e m a i s)
    (p v : Nat) (fit : Fits p 8) (lt : v < 2^64)
    (permit : ∀ q, Within p 8 q → Writable m a q)
    (hi : i < 48) (nr : isReturn instrs[i]! = false) (nc : isCall instrs[i]! = false)
    (step : s.mem.canWrite (addr p) 8 = true →
      e.prog.evalInst instrs[i]! s = (s.setMem (s.mem.write64 (addr p) (addr v))).advancePC)
    (eventEq : event instrs[i]! s = wr e i p)
    {log : List Event} (next : ∀ t, After e m a (i+1) t → (∀ k, get t k = get s k) →
      Lantern.Reference.NodeNewBlock.Store s.mem.read8 t.mem.read8 p v → Runs e m a t log) :
    Runs e m a s (wr e i p :: log) := by
  have can : s.mem.canWrite (addr p) 8 = true :=
    canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (permit _
      (addr_within_sub fit (by decide : 0+8 ≤ 8) hj)))
  let post := s.mem.write64 (addr p) (addr v)
  let t := (s.setMem post).advancePC
  have w : Fragment e s t (wr e i p) :=
    one (i := ⟨i,hi⟩) ha.1 h.code h.running h.pc nr nc (step can) eventEq
  have T : After e m a (i+1) t := by
    refine ⟨advancePcAt (s := s.setMem post) h.pc,h.running,h.sp,h.fp,h.out,h.saved,
      codeAfterStore ha.1 fit (addr v) (fun q hw => ha.2.dataApart q (permit q hw)) h.code,?_⟩
    intro q hw
    change post.canWrite q 1 = true
    simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hw
  have store : Lantern.Reference.NodeNewBlock.Store s.mem.read8 t.mem.read8 p v :=
    ⟨⟨lt,(readLE_write64 s.mem p (addr v) fit).trans (Nat.mod_eq_of_lt lt)⟩,
      read8_write64_outside s.mem _ fit (addr v)⟩
  obtain ⟨f,walk,ok⟩ := next t T (fun _ => rfl) store
  exact ⟨f,w _ _ walk,ok⟩

private theorem done {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} (h : After e m a 46 s) (c : Clearing m a 31 true s.mem.read8) :
    Runs e m a s [quiet e 46, quiet e 47] := by
  let d := (put s 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 47 := advancePcAt (s := put s 0 0) h.pc
  have first : Fragment e s d (quiet e 46) :=
    one (i := ⟨46,by decide⟩) ha.1 h.code h.running h.pc rfl rfl
      (movZStep e.prog s 0 0) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨47,by decide⟩) ha.1 h.code pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 47 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  refine ⟨f,first _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,c.done,c.frame⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl


private theorem clear {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s : State} {n : Nat}
    (h : After e m a (14+n) s) (c : Clearing m a n false s.mem.read8)
    (ptr : get s 9 = addr (dest m a)) (ix : get s 11 = addr (index m a))
    (hn : n < 31) (op : instrs[14+n]! = clearWord (addr (n*8)))
    {log : List Event} (next : ∀ t, After e m a (14+(n+1)) t → Clearing m a (n+1) false t.mem.read8 →
      get t 9 = addr (dest m a) → get t 11 = addr (index m a) → Runs e m a t log) :
    Runs e m a s (wr e (14+n) (dest m a+n*8) :: log) := by
  have loc : get s 9 + addr (n*8) = addr (dest m a+n*8) := by rw [ptr,← BitVec.ofNat_add]
  refine write ha h _ 0 (he.wordFit (by omega : n*8+8 ≤ 248)) (by decide)
    (writeRow (by omega)) (by omega) (by rw [op];rfl) (by rw [op];rfl) ?_ ?_ ?_
  · intro can
    rw [op,clearStep _ _ _ (loc.symm ▸ can),loc];rfl
  · rw [op]
    exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
  · intro t ht keep st
    exact next t ht (c.next he hn st) ((keep 9).trans ptr) ((keep 11).trans ix)

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s0 : State}
    (h0 : After e m a 14 s0) (c0 : Clearing m a 0 false s0.mem.read8)
    (ptr0 : get s0 9 = addr (dest m a)) (ix0 : get s0 11 = addr (index m a)) :
    Runs e m a s0 (finishLog e m a) := by
  refine clear he ha h0 c0 ptr0 ix0 (by decide) rfl ?_
  intro s1 h1 c1 ptr1 ix1
  refine clear he ha h1 c1 ptr1 ix1 (by decide) rfl ?_
  intro s2 h2 c2 ptr2 ix2
  refine clear he ha h2 c2 ptr2 ix2 (by decide) rfl ?_
  intro s3 h3 c3 ptr3 ix3
  refine clear he ha h3 c3 ptr3 ix3 (by decide) rfl ?_
  intro s4 h4 c4 ptr4 ix4
  refine clear he ha h4 c4 ptr4 ix4 (by decide) rfl ?_
  intro s5 h5 c5 ptr5 ix5
  refine clear he ha h5 c5 ptr5 ix5 (by decide) rfl ?_
  intro s6 h6 c6 ptr6 ix6
  refine clear he ha h6 c6 ptr6 ix6 (by decide) rfl ?_
  intro s7 h7 c7 ptr7 ix7
  refine clear he ha h7 c7 ptr7 ix7 (by decide) rfl ?_
  intro s8 h8 c8 ptr8 ix8
  refine clear he ha h8 c8 ptr8 ix8 (by decide) rfl ?_
  intro s9 h9 c9 ptr9 ix9
  refine clear he ha h9 c9 ptr9 ix9 (by decide) rfl ?_
  intro s10 h10 c10 ptr10 ix10
  refine clear he ha h10 c10 ptr10 ix10 (by decide) rfl ?_
  intro s11 h11 c11 ptr11 ix11
  refine clear he ha h11 c11 ptr11 ix11 (by decide) rfl ?_
  intro s12 h12 c12 ptr12 ix12
  refine clear he ha h12 c12 ptr12 ix12 (by decide) rfl ?_
  intro s13 h13 c13 ptr13 ix13
  refine clear he ha h13 c13 ptr13 ix13 (by decide) rfl ?_
  intro s14 h14 c14 ptr14 ix14
  refine clear he ha h14 c14 ptr14 ix14 (by decide) rfl ?_
  intro s15 h15 c15 ptr15 ix15
  refine clear he ha h15 c15 ptr15 ix15 (by decide) rfl ?_
  intro s16 h16 c16 ptr16 ix16
  refine clear he ha h16 c16 ptr16 ix16 (by decide) rfl ?_
  intro s17 h17 c17 ptr17 ix17
  refine clear he ha h17 c17 ptr17 ix17 (by decide) rfl ?_
  intro s18 h18 c18 ptr18 ix18
  refine clear he ha h18 c18 ptr18 ix18 (by decide) rfl ?_
  intro s19 h19 c19 ptr19 ix19
  refine clear he ha h19 c19 ptr19 ix19 (by decide) rfl ?_
  intro s20 h20 c20 ptr20 ix20
  refine clear he ha h20 c20 ptr20 ix20 (by decide) rfl ?_
  intro s21 h21 c21 ptr21 ix21
  refine clear he ha h21 c21 ptr21 ix21 (by decide) rfl ?_
  intro s22 h22 c22 ptr22 ix22
  refine clear he ha h22 c22 ptr22 ix22 (by decide) rfl ?_
  intro s23 h23 c23 ptr23 ix23
  refine clear he ha h23 c23 ptr23 ix23 (by decide) rfl ?_
  intro s24 h24 c24 ptr24 ix24
  refine clear he ha h24 c24 ptr24 ix24 (by decide) rfl ?_
  intro s25 h25 c25 ptr25 ix25
  refine clear he ha h25 c25 ptr25 ix25 (by decide) rfl ?_
  intro s26 h26 c26 ptr26 ix26
  refine clear he ha h26 c26 ptr26 ix26 (by decide) rfl ?_
  intro s27 h27 c27 ptr27 ix27
  refine clear he ha h27 c27 ptr27 ix27 (by decide) rfl ?_
  intro s28 h28 c28 ptr28 ix28
  refine clear he ha h28 c28 ptr28 ix28 (by decide) rfl ?_
  intro s29 h29 c29 ptr29 ix29
  refine clear he ha h29 c29 ptr29 ix29 (by decide) rfl ?_
  intro s30 h30 c30 ptr30 ix30
  refine clear he ha h30 c30 ptr30 ix30 (by decide) rfl ?_
  intro s31 h31 c31 _ ix31
  have loc : get s31 1 + 0 = addr a.out := by rw [h31.out];exact BitVec.add_zero _
  have lt : index m a < 2^64 := by have := bound m a;have := he.countBound;omega
  refine write ha h31 _ _ he.outFit lt (fun _ hw => Or.inr (Or.inr hw)) (by decide) rfl rfl ?_ ?_ ?_
  · intro can
    change e.prog.evalInst (publish 11 1 0) s31 = _
    rw [storeStep _ _ _ _ _ (loc.symm ▸ can),loc,ix31]
  · exact Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
  · intro t ht _ st
    exact done ha ht (c31.publish he (by decide) st)

private theorem inc (p : Program) (s : State) (d : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD d d v) s = (put s d (get s d + v.setWidth 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]

private theorem appendSlot {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s : State} (h : Ready e a 12 s)
    (last : index m a = a.count) (ptr : get s 9 = addr (dest m a))
    (size : get s 10 = addr a.count) (ix : get s 11 = addr (index m a)) :
    Runs e m a s (quiet e 12 :: wr e 13 (countPtr a) :: finishLog e m a) := by
  let b := (put s 10 (get s 10 + 1)).advancePC
  have B : Ready e a 13 b := advance h 10 (by decide) _
  have w : Fragment e s b (quiet e 12) :=
    one (s := s) (i := ⟨12,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl
      (inc _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  suffices rest : Runs e m a b (wr e 13 (countPtr a) :: finishLog e m a) by
    obtain ⟨f,wk,ok⟩ := rest
    exact ⟨f,w _ _ wk,ok⟩
  have loc : get b 0 + 72 = addr (countPtr a) := by rw [B.right];exact (BitVec.ofNat_add ..).symm
  have val : get b 10 = addr (a.count+1) := by
    simp (config := {decide := true}) only [b,getNext,getPutSame,size]
    exact (BitVec.ofNat_add ..).symm
  refine write ha (afterStart ha B) _ _ he.countFit he.countBound (fun _ h => Or.inl h) (by decide) rfl rfl ?_ ?_ ?_
  · intro can
    change e.prog.evalInst (publish 10 0 72) b = _
    rw [storeStep _ _ _ _ _ (loc.symm ▸ can),loc,val]
  · exact Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
  · intro t ht keep st
    apply finish he ha ht (extend last (by rw [B.mem];exact ha.2.memory) st)
    · simp (config := {decide := true}) only [keep,b,getNext,getPutOther,ptr]
    · simp (config := {decide := true}) only [keep,b,getNext,getPutOther,ix]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


private theorem checkZero (p : Program) (s : State) (offset : BitVec 64) :
    p.evalInst (.cbz .W64 false (r 12) offset) s =
      if get s 12 = 0 then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]



private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ s, Ready e a 4 s → get s 9 = addr (row a i) → get s 10 = addr a.count →
    get s 11 = addr i → Runs e m a s (scan e m a i n)

private theorem goBack {e : Env} {a : Args} {t : State} (h : Ready e a 11 t) :
    ∀ off : BitVec 64, addr (4*11) + off = addr (4*4) → Ready e a 4 (t.setPC (t.pc+off)) := by
  intro off jump
  exact ⟨pcForward h.pc off jump,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩


private theorem resume {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (i n : Nat) (next : Chain e m a (i+1) n)
    {s : State} (h : Ready e a 9 s) (ptr : get s 9 = addr (row a i))
    (size : get s 10 = addr a.count) (ix : get s 11 = addr i) :
    Runs e m a s (quiet e 9 :: quiet e 10 :: quiet e 11 :: scan e m a (i+1) n) := by
  let b := (put s 9 (get s 9+248)).advancePC
  let t := (put b 11 (get b 11+1)).advancePC
  let u := t.setPC (t.pc+(-28))
  have B : Ready e a 10 b := advance h 9 (by decide) _
  have T : Ready e a 11 t := advance B 11 (by decide) _
  have U : Ready e a 4 u := goBack T (-28) (by decide)
  have w9 : Fragment e s b (quiet e 9) :=
    one (s := s) (i := ⟨9,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl (inc _ _ _ _)
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have w10 : Fragment e b t (quiet e 10) :=
    one (s := b) (i := ⟨10,by decide⟩) ha.1 (B.mem.symm ▸ ha.2.loaded) B.running B.pc rfl rfl (bump _ _)
      (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
  have w11 : Fragment e t u (quiet e 11) :=
    one (s := t) (i := ⟨11,by decide⟩) ha.1 (T.mem.symm ▸ ha.2.loaded) T.running T.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨T.pc,T.sp,rfl,rfl⟩)
  have row' : get u 9 = addr (row a (i+1)) := by
    simp (config := {decide := true}) only [u,t,b,getPc,getNext,getPutOther,getPutSame,ptr,nextRow]
  have size' : get u 10 = addr a.count := by
    simp (config := {decide := true}) only [u,t,b,getPc,getNext,getPutOther,size]
  have ix' : get u 11 = addr (i+1) := by
    simp (config := {decide := true}) only [u,t,b,getPc,getNext,getPutOther,getPutSame,ix]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨f,w,ok⟩ := next u U row' size' ix'
  exact ⟨f,w9 _ _ (w10 _ _ (w11 _ _ w)),ok⟩


private theorem subtract (p : Program) (s : State) :
    p.evalInst (immOp .SUB 12 12 9) s = (put s 12 (get s 12 - 9#64)).advancePC := by
  change (put s 12 (AddWithCarry64 (get s 12) (~~~9#64) true).1).advancePC = _
  rw [subResult]

private theorem probe {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (total : i+n = index m a)
    (lt : i < a.count) (next : ∀ k, n = k+1 → Chain e m a (i+1) k)
    {s : State} (h : Ready e a 6 s) (ptr : get s 9 = addr (row a i))
    (size : get s 10 = addr a.count) (ix : get s 11 = addr i) :
    Runs e m a s (readLog e 6 (statusPtr a i) :: quiet e 7 :: quiet e 8 ::
      (match n with
        | 0 => finishLog e m a
        | k+1 => quiet e 9 :: quiet e 10 :: quiet e 11 :: scan e m a (i+1) k)) := by
  let b := (put s 12 (addr (u64At m (statusPtr a i)))).advancePC
  let t := (put b 12 (get b 12-9)).advancePC
  have B : Ready e a 7 b := advance h 12 (by decide) _
  have T : Ready e a 8 t := advance B 12 (by decide) _
  have w6 : Fragment e s b (readLog e 6 (statusPtr a i)) :=
    readStep ha h 12 9 88 (statusPtr a i) (by decide) rfl (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (fun _ hj => readRow lt _ (addr_within_sub (he.nextFit lt) (by decide : 0+8 ≤ 8) hj))
  have w7 : Fragment e b t (quiet e 7) :=
    one (s := b) (i := ⟨7,by decide⟩) ha.1 (B.mem.symm ▸ ha.2.loaded) B.running B.pc rfl rfl (subtract _ _)
      (Event.mk.injEq .. |>.mpr ⟨B.pc,B.sp,rfl,rfl⟩)
  have w8 : Fragment e t (e.prog.evalInst (.cbz .W64 false (r 12) 24) t) (quiet e 8) :=
    one (s := t) (i := ⟨8,by decide⟩) ha.1 (T.mem.symm ▸ ha.2.loaded) T.running T.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨T.pc,T.sp,rfl,rfl⟩)
  have test : get t 12 = 0 ↔ i = index m a := by
    simp (config := {decide := true}) only [t,b,getNext,getPutSame]
    exact statusMatch (by omega) lt
  have row' : get t 9 = addr (row a i) := by
    simp (config := {decide := true}) only [t,b,getNext,getPutOther,ptr]
  have ix' : get t 11 = addr i := by
    simp (config := {decide := true}) only [t,b,getNext,getPutOther,ix]
  rw [checkZero] at w8
  cases n with
  | zero =>
    have last : i = index m a := by omega
    rw [ite_eq_left (test.mpr last)] at w8
    have H : Ready e a 14 (t.setPC (t.pc+24)) :=
      ⟨pcForward T.pc 24 (by decide),T.running,T.mem,T.sp,T.fp,T.right,T.out,T.saved⟩
    rw [last] at row' ix'
    obtain ⟨f,w,ok⟩ := finish he ha (afterStart ha H)
      (reuse he (by omega) (by rw [H.mem];exact ha.2.memory)) row' ix'
    exact ⟨f,w6 _ _ (w7 _ _ (w8 _ _ w)),ok⟩
  | succ k =>
    rw [ite_eq_right (fun z => by have := test.mp z;omega)] at w8
    have H : Ready e a 9 t.advancePC :=
      ⟨advancePcAt T.pc,T.running,T.mem,T.sp,T.fp,T.right,T.out,T.saved⟩
    have size' : get t 10 = addr a.count := by
      simp (config := {decide := true}) only [t,b,getNext,getPutOther,size]
    obtain ⟨f,w,ok⟩ := resume ha i k (next k rfl) H row' size' ix'
    exact ⟨f,w6 _ _ (w7 _ _ (w8 _ _ w)),ok⟩


private theorem check {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (fit : i+n = index m a)
    (next : ∀ k, n = k+1 → Chain e m a (i+1) k) : Chain e m a i n := by
  intro s h ptr size ix
  let b := (s.setPState (AddWithCarry64 (addr i) (~~~addr a.count) true).2).advancePC
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 11) (r 10)) s = b := by
    rw [cmpStep,ix,size]
  have pb : b.pc = pcAt e 5 := advancePcAt (s := s.setPState _) h.pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have w4 : Fragment e s b (quiet e 4) :=
    one (s := s) (i := ⟨4,by decide⟩) ha.1 loaded h.running h.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have w5 : Fragment e b (e.prog.evalInst (.bCond .EQ 28) b) (quiet e 5) :=
    one (s := b) (i := ⟨5,by decide⟩) ha.1 loaded h.running pb rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pb,h.sp,rfl,rfl⟩)
  have le := bound m a
  have lim := he.countBound
  have eq : addr i = addr a.count ↔ i = a.count := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64),Nat.mod_eq_of_lt (by omega : a.count < 2^64)]
  have branch : e.prog.evalInst (.bCond .EQ 28) b =
      if i = a.count then b.setPC (b.pc+28) else b.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (addr i) (~~~addr a.count) true).2 then _ else _) = _
    simp only [condEQ,decide_eq_true_eq,eq]
  rw [branch] at w5
  by_cases endCount : i = a.count
  · have last : i = index m a := by omega
    rw [ite_eq_left endCount] at w5
    have H : Ready e a 12 (b.setPC (b.pc+28)) :=
      ⟨pcForward pb 28 (by decide),h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    rw [last] at ptr ix
    obtain ⟨f,w,ok⟩ := appendSlot he ha H (by omega) ptr size ix
    rw [show n = 0 by omega,scan,ite_eq_left endCount]
    exact ⟨f,w4 _ _ (w5 _ _ w),ok⟩
  rw [ite_eq_right endCount] at w5
  have H : Ready e a 6 b.advancePC :=
    ⟨advancePcAt pb,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
  obtain ⟨f,w,ok⟩ := probe he ha i n fit (by omega) next H ptr size ix
  cases n with
  | zero =>
    rw [scan,ite_eq_right endCount]
    exact ⟨f,w4 _ _ (w5 _ _ w),ok⟩
  | succ k => exact ⟨f,w4 _ _ (w5 _ _ w),ok⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (fit : i+n = index m a) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero => exact check he ha i 0 fit (by intro k hk;omega)
  | succ k ih =>
    apply check he ha i (k+1) fit
    intro j eq
    have : j = k := by omega
    subst j
    exact ih (i+1) (by omega)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have db : get s0 0 = addr a.node := ha.2.argRegs 0 (by simp [argsList])
  have H0 : Ready e a 0 s0 :=
    ⟨pc,ha.2.running,rfl,rfl,rfl,db,
      ha.2.argRegs 1 (by simp [argsList]),fun _ _ _ => rfl⟩
  let s1 := (put s0 9 (addr (u64At m (a.node+64)))).advancePC
  have w0 : Fragment e s0 s1 (readLog e 0 (a.node+64)) :=
    readStep ha H0 9 0 64 (a.node+64) (by decide) rfl
      (by rw [db];exact (BitVec.ofNat_add ..).symm)
      (fun _ hj => Or.inl (addr_within_sub he.headFit (by decide : 0+8 ≤ 16) hj))
  have H1 : Ready e a 1 s1 := advance H0 9 (by decide) _
  let s2 := (put s1 9 (get s1 0 + get s1 9)).advancePC
  have w1 : Fragment e s1 s2 (quiet e 1) :=
    one (s := s1) (i := ⟨1,by decide⟩) ha.1 ha.2.loaded ha.2.running H1.pc rfl rfl
      (addRegStep _ _ 9 0 9) (Event.mk.injEq .. |>.mpr ⟨H1.pc,rfl,rfl,rfl⟩)
  have H2 : Ready e a 2 s2 := advance H1 9 (by decide) _
  let s3 := (put s2 10 (addr (u64At m (countPtr a)))).advancePC
  have w2 : Fragment e s2 s3 (readLog e 2 (countPtr a)) :=
    readStep ha H2 10 0 72 (countPtr a) (by decide) rfl
      (by rw [H2.right];exact (BitVec.ofNat_add ..).symm)
      (fun _ hj => Or.inl (addr_within_sub he.headFit (by decide : 8+8 ≤ 16) hj))
  have H3 : Ready e a 3 s3 := advance H2 10 (by decide) _
  let s4 := (put s3 11 0).advancePC
  have w3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 ha.2.loaded ha.2.running H3.pc rfl rfl
      (movZStep _ _ 11 0) (Event.mk.injEq .. |>.mpr ⟨H3.pc,rfl,rfl,rfl⟩)
  have H4 : Ready e a 4 s4 := advance H3 11 (by decide) _
  have base : get s4 9 = addr (row a 0) := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPutSame,getPutOther,db,he.offsetEq]
    exact (BitVec.ofNat_add ..).symm
  have size : get s4 10 = addr a.count := by
    simp (config := {decide := true}) only [s4,s3,getNext,getPutSame,getPutOther,he.countEq]
  have ix : get s4 11 = addr 0 := by
    simp (config := {decide := true}) only [s4,getNext,getPutSame]
  obtain ⟨f,w,ok⟩ := loop he ha (index m a) 0 (Nat.zero_add _) s4 H4 base size ix
  exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ w))),ok⟩

private def permitted (m : Lantern.Reference.Memory) (a : Args) (x : DataAccess) : Prop :=
  ∀ j, j < x.bytes → if x.write then Writable m a (x.address + addr j)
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

private theorem wordWithin {p j : Nat} (fit : Fits p 8) (hj : j < 8) :
    Within p 8 (addr p + addr j) :=
  addr_within_sub fit (by decide : 0+8 ≤ 8) hj


private theorem Safe.write {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i p : Nat) (fit : Fits p 8) (ok : ∀ q, Within p 8 q → Writable m a q) :
    Safe e m a (wr e i p :: l) (fuel+1) := by
  apply h.add i [⟨true,addr p,8⟩]
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  exact ok _ (wordWithin fit hj)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e m a (footprint e m a) (stepBound m a) := by
  have nil : Safe e m a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have k31 := ((nil.skip 47).skip 46).write 45 a.out he.outFit (fun _ hw => Or.inr (Or.inr hw))
  have k30 := k31.write 44 (dest m a+240) (he.wordFit (by decide)) (writeRow (by decide))
  have k29 := k30.write 43 (dest m a+232) (he.wordFit (by decide)) (writeRow (by decide))
  have k28 := k29.write 42 (dest m a+224) (he.wordFit (by decide)) (writeRow (by decide))
  have k27 := k28.write 41 (dest m a+216) (he.wordFit (by decide)) (writeRow (by decide))
  have k26 := k27.write 40 (dest m a+208) (he.wordFit (by decide)) (writeRow (by decide))
  have k25 := k26.write 39 (dest m a+200) (he.wordFit (by decide)) (writeRow (by decide))
  have k24 := k25.write 38 (dest m a+192) (he.wordFit (by decide)) (writeRow (by decide))
  have k23 := k24.write 37 (dest m a+184) (he.wordFit (by decide)) (writeRow (by decide))
  have k22 := k23.write 36 (dest m a+176) (he.wordFit (by decide)) (writeRow (by decide))
  have k21 := k22.write 35 (dest m a+168) (he.wordFit (by decide)) (writeRow (by decide))
  have k20 := k21.write 34 (dest m a+160) (he.wordFit (by decide)) (writeRow (by decide))
  have k19 := k20.write 33 (dest m a+152) (he.wordFit (by decide)) (writeRow (by decide))
  have k18 := k19.write 32 (dest m a+144) (he.wordFit (by decide)) (writeRow (by decide))
  have k17 := k18.write 31 (dest m a+136) (he.wordFit (by decide)) (writeRow (by decide))
  have k16 := k17.write 30 (dest m a+128) (he.wordFit (by decide)) (writeRow (by decide))
  have k15 := k16.write 29 (dest m a+120) (he.wordFit (by decide)) (writeRow (by decide))
  have k14 := k15.write 28 (dest m a+112) (he.wordFit (by decide)) (writeRow (by decide))
  have k13 := k14.write 27 (dest m a+104) (he.wordFit (by decide)) (writeRow (by decide))
  have k12 := k13.write 26 (dest m a+96) (he.wordFit (by decide)) (writeRow (by decide))
  have k11 := k12.write 25 (dest m a+88) (he.wordFit (by decide)) (writeRow (by decide))
  have k10 := k11.write 24 (dest m a+80) (he.wordFit (by decide)) (writeRow (by decide))
  have k9 := k10.write 23 (dest m a+72) (he.wordFit (by decide)) (writeRow (by decide))
  have k8 := k9.write 22 (dest m a+64) (he.wordFit (by decide)) (writeRow (by decide))
  have k7 := k8.write 21 (dest m a+56) (he.wordFit (by decide)) (writeRow (by decide))
  have k6 := k7.write 20 (dest m a+48) (he.wordFit (by decide)) (writeRow (by decide))
  have k5 := k6.write 19 (dest m a+40) (he.wordFit (by decide)) (writeRow (by decide))
  have k4 := k5.write 18 (dest m a+32) (he.wordFit (by decide)) (writeRow (by decide))
  have k3 := k4.write 17 (dest m a+24) (he.wordFit (by decide)) (writeRow (by decide))
  have k2 := k3.write 16 (dest m a+16) (he.wordFit (by decide)) (writeRow (by decide))
  have k1 := k2.write 15 (dest m a+8) (he.wordFit (by decide)) (writeRow (by decide))
  have k0 := k1.write 14 (dest m a+0) (he.wordFit (by decide)) (writeRow (by decide))
  have tail : Safe e m a (finishLog e m a) 34 := k0
  have probeRead (i : Nat) (lt : i < a.count) (j : Nat) (hj : j < 8) :
      Readable a (addr (statusPtr a i) + addr j) :=
    readRow lt _ (wordWithin (he.nextFit lt) hj)
  have aux (n i : Nat) (le : i+n ≤ a.count) : Safe e m a (scan e m a i n) (8*n+39) := by
    induction n generalizing i with
    | zero =>
      rw [scan]
      by_cases h : i = a.count
      · rw [ite_eq_left h]
        have done := (((tail.write 13 (countPtr a) he.countFit (fun _ hw => Or.inl hw)).skip 12).skip 5).skip 4
        exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by decide)⟩
      · rw [ite_eq_right h]
        exact ((((tail.skip 8).skip 7).read 6 _ (probeRead i (by omega))).skip 5).skip 4
    | succ n ih =>
      rw [scan,show 8*(n+1)+39 = 8*n+39+8 by omega]
      have b := (((ih (i+1) (by omega)).skip 11).skip 10).skip 9
      exact ((((b.skip 8).skip 7).read 6 _ (probeRead i (by omega))).skip 5).skip 4
  have le := bound m a
  have c := ((aux (index m a) 0 (by omega)).skip 3).read 2 (countPtr a)
    (fun _ hj => Or.inl (by have h := wordWithin he.countFit hj;unfold Within countPtr at *;omega))
  have done := (c.skip 1).read 0 (a.node+64)
    (fun _ hj => Or.inl (addr_within_sub he.headFit (by decide : 0+8 ≤ 16) hj))
  exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by unfold stepBound;omega)⟩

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
    exact out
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

  have size := positionsAgree he hm
  have d : dest m₁ a = dest m₂ a := by rw [dest,dest,size]
  have aux (n i : Nat) : scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,readLog,wr,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1,d]
    | succ n ih =>
      rw [scan,scan,ih]
      simp only [readLog,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,size,aux,readLog,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeNewBlock.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2100000, 376, 128, 0, 376⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q.toNat = 0x2000078 then 128 else if q.toNat = 0x2000088 then 120 else if q.toNat = 0x2000089 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 192 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.node)).write 1 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 192
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 192 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 192),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 192 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | exact Or.inl (by decide)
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
      change Writable sampleMem.read8 sampleArgs q at hq
      simp only [Writable,Within,countPtr,sampleArgs,dest,row,table,index,search] at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 192 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Readable sampleArgs q at hq
      simp only [Readable,sampleArgs,Within,table] at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleMem.read8 sampleArgs q at hq
      simp only [Writable,Within,countPtr,sampleArgs,dest,row,table,index,search] at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.NodeNewBlock
