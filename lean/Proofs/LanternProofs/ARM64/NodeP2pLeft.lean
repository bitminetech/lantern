import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeP2pLeft
import LanternModels.ARM64.lantern_node_p2p_leftImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeP2pLeft

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeP2pLeft
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 17*a.bytes+12

abbrev words := lantern_node_p2p_left.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

def instrs : Array Instr :=
  #[field 10 1 0, field 11 2 0, movZ 9 0, immOp .ADD 12 10 0, movZ 13 0,
    regOp .SUBS .xzr (r 9) (r 10), .bCond .EQ 64,
    regOp .ADD (r 14) (r 0) (r 9), field 15 14 8, .addSubImm .W64 .SUBS .xzr (r 15) 8 false,
    .bCond .NE 36, .cbz .W64 false (r 11) 12, immOp .SUB 11 11 1, .b 24,
    regOp .SUBS .xzr (r 12) (r 10), .bCond .NE 8,
    immOp .ADD 12 9 0, field 15 14 16, regOp .ADD (r 13) (r 13) (r 15),
    field 15 14 0, regOp .ADD (r 9) (r 9) (r 15), .b (-64),
    publish 12 3 0, publish 13 3 8, movZ 0 0, retInst]

theorem decoded (i : Fin 26) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 104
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 26} (pc : s.pc = pcAt e i.val) :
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

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 104 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 104 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 26}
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
  right : get s 0 = addr a.table
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def wr (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩


def carry (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 14 :: quiet e 15 :: (if (progress m a i).first = a.bytes then quiet e 16 :: tail else tail)

def picked (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 11 :: (if (progress m a i).skip = 0 then
    carry e m a i (readLog e 17 (atIndex m a i+16) :: quiet e 18 :: tail)
    else quiet e 12 :: quiet e 13 :: tail)

def classify (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  quiet e 7 :: readLog e 8 (atIndex m a i+8) :: quiet e 9 :: quiet e 10 ::
    (if kind m a i = 8 then picked e m a i tail else tail)

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => [quiet e 5,quiet e 6,wr e 22 a.out,wr e 23 (a.out+8),quiet e 24,quiet e 25]
  | i, n+1 => quiet e 5 :: quiet e 6 :: classify e m a i (readLog e 19 (atIndex m a i+0) ::
      quiet e 20 :: quiet e 21 :: scan e m a (i+1) n)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.query :: readLog e 1 a.accepted :: quiet e 2 :: quiet e 3 :: quiet e 4 ::
    scan e m a 0 (count m a)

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

private theorem advance {e : Env} {s : State} {i : Nat} {a : Args}
    (h : Ready e a i s) (d : Nat) (hd : 9 ≤ d ∧ d ≤ 15) (v : BitVec 64) :
    Ready e a (i+1) (put s d v).advancePC := by
  refine ⟨advancePcAt (s := put s d v) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩
  · rcases (show d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) only [getNext,getPutOther,h.right]
  · rcases (show d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) only [getNext,getPutOther,h.out]
  · intro j lo up
    simp only [getNext,getPutOther _ _ _ _ (apartReg lo up (show d < 18 by omega)),h.saved j lo up]

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (hi : i < 26) (op : instrs[i]! = field dst base (addr off))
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
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  code : e.prog.CodeLoaded s.mem
  write : ∀ q, Within a.out 16 q → s.mem.canWrite q 1 = true

private theorem afterStart {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s) : After e m a i s :=
  ⟨h.pc,h.running,h.sp,h.fp,h.out,h.saved,h.mem.symm ▸ ha.2.loaded,
    fun q hw => by rw [h.mem];exact (ha.2.writePerm q hw).2⟩

private theorem write {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {s : State} (h : After e m a i s)
    (p v : Nat) (fit : Fits p 8) (lt : v < 2^64)
    (permit : ∀ q, Within p 8 q → Within a.out 16 q)
    (hi : i < 26) (nr : isReturn instrs[i]! = false) (nc : isCall instrs[i]! = false)
    (step : s.mem.canWrite (addr p) 8 = true →
      e.prog.evalInst instrs[i]! s = (s.setMem (s.mem.write64 (addr p) (addr v))).advancePC)
    (eventEq : event instrs[i]! s = wr e i p)
    {log : List Event} (next : ∀ t, After e m a (i+1) t → (∀ k, get t k = get s k) →
      Lantern.Reference.NodeP2pLeft.Store s.mem.read8 t.mem.read8 p v → Runs e m a t log) :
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
  have store : Lantern.Reference.NodeP2pLeft.Store s.mem.read8 t.mem.read8 p v :=
    ⟨⟨lt,(readLE_write64 s.mem p (addr v) fit).trans (Nat.mod_eq_of_lt lt)⟩,
      read8_write64_outside s.mem _ fit (addr v)⟩
  obtain ⟨f,walk,ok⟩ := next t T (fun _ => rfl) store
  exact ⟨f,w _ _ walk,ok⟩

private theorem done {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} (h : After e m a 24 s) (c : result m a Status.OK s.mem.read8)
    (frame : ∀ q, ¬Within a.out 16 q → s.mem.read8 q = m q) :
    Runs e m a s [quiet e 24, quiet e 25] := by
  let d := (put s 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 25 := advancePcAt (s := put s 0 0) h.pc
  have first : Fragment e s d (quiet e 24) :=
    one (i := ⟨24,by decide⟩) ha.1 h.code h.running h.pc rfl rfl
      (movZStep e.prog s 0 0) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨25,by decide⟩) ha.1 h.code pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 25 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  refine ⟨f,first _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,c,frame⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl



variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i n : Nat}

private theorem finish (ha : admitted e m a) (he : Entry m a)
    {s : State} (h : Ready e a 22 s) (first : get s 12 = addr (ref m a).first)
    (total : get s 13 = addr (ref m a).total) :
    Runs e m a s [wr e 22 a.out,wr e 23 (a.out+8),quiet e 24,quiet e 25] := by
  have loc : get s 3 + 0 = addr a.out := by rw [h.out];exact BitVec.add_zero _
  have l : ∀ q, Within a.out 8 q → Within a.out 16 q := by intros;unfold Within at *;omega
  have r : ∀ q, Within (a.out+8) 8 q → Within a.out 16 q := by intros;unfold Within at *;omega
  refine write ha (afterStart ha h) _ _ he.outFit (he.firstLt (Nat.le_refl _)) l (by decide) rfl rfl ?_ ?_ ?_
  · intro can
    change e.prog.evalInst (publish 12 3 0) s = _
    rw [storeStep _ _ _ _ _ (loc.symm ▸ can),loc,first];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
  intro t ht keep st
  have loc8 : get t 3 + 8 = addr (a.out+8) := by rw [ht.out];exact (BitVec.ofNat_add ..).symm
  refine write ha ht _ _ he.outFit8 (he.totalLt (Nat.le_refl _)) r (by decide) rfl rfl ?_ ?_ ?_
  · intro can
    change e.prog.evalInst (publish 13 3 8) t = _
    rw [storeStep _ _ _ _ _ (loc8.symm ▸ can),loc8,keep,total];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨ht.pc,ht.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc8,rfl⟩
  intro b hb _ bt
  have eq : s.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
  rw [eq] at st
  apply done ha hb (publishBoth he st bt)
  intro q hq
  exact (bt.outside q (fun w => hq (r q w))).trans (st.outside q (fun w => hq (l q w)))

private theorem putStep (_ha : admitted e m a) {s : State} (h : Ready e a i s)
    (d : Nat) (hd : 9 ≤ d ∧ d ≤ 15) (v : BitVec 64) (ev : Event)
    (frag : Fragment e s (put s d v).advancePC ev)
    {tail : List Event} (next : ∀ t, Ready e a (i+1) t → get t d = v →
      (∀ k, k ≤ 15 → k ≠ d → get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (ev :: tail) := by
  obtain ⟨f,w,ok⟩ := next _ (advance h d hd v)
    (by rw [getNext,getPutSame _ _ _ (by intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega)]) (by
      intro k hk ne
      rw [getNext,getPutOther]
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at this
      omega)
  exact ⟨f,frag _ _ w,ok⟩

private theorem regStep (ha : admitted e m a) {s : State} (h : Ready e a i s)
    (d : Nat) (hd : 9 ≤ d ∧ d ≤ 15) (v : BitVec 64) (hi : i < 26)
    (nr : isReturn instrs[i]! = false) (nc : isCall instrs[i]! = false)
    (eq : e.prog.evalInst instrs[i]! s = (put s d v).advancePC)
    (ev : event instrs[i]! s = quiet e i)
    {tail : List Event} (next : ∀ t, Ready e a (i+1) t → get t d = v →
      (∀ k, k ≤ 15 → k ≠ d → get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e i :: tail) :=
  putStep ha h d hd v _ (one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc nr nc eq ev) next

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


private theorem checkZero (p : Program) (s : State) (offset : BitVec 64) :
    p.evalInst (.cbz .W64 false (r 11) offset) s =
      if get s 11 = 0 then s.setPC (s.pc + offset) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq]




private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq]
  bv_omega

private theorem move (p : Program) (s : State) (src : Nat) :
    p.evalInst (immOp .ADD 12 src 0) s = (put s 12 (get s src)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]
  <;> rfl

private theorem cmpImm (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr (r 15) 8 false) s =
      (s.setPState (AddWithCarry64 (get s 15) (~~~8) true).2).advancePC := by
  rfl

private theorem predStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1) true).1).advancePC = _
  rw [subResult]

private theorem branch5 (ha : admitted e m a) {s : State} (h : Ready e a 5 s)
    {tail : List Event}
    (next : ∀ t, Ready e a (if get s 9 = get s 10 then 22 else 7) t →
      (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e 5 :: quiet e 6 :: tail) := by
  let b := (s.setPState (AddWithCarry64 (get s 9) (~~~(get s 10)) true).2).advancePC
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s = b := cmpStep _ _ _ _
  have pb : b.pc = pcAt e 6 := advancePcAt (s := s.setPState _) h.pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have w : Fragment e s b (quiet e 5) :=
    one (s := s) (i := ⟨5,by decide⟩) ha.1 loaded h.running h.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have v : Fragment e b (e.prog.evalInst (.bCond .EQ 64) b) (quiet e 6) :=
    one (s := b) (i := ⟨6,by decide⟩) ha.1 loaded h.running pb rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pb,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .EQ 64) b =
      if get s 9 = get s 10 then b.setPC (b.pc+64) else b.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (get s 9) (~~~(get s 10)) true).2 then _ else _) = _
    simp only [condEQ,decide_eq_true_eq]
  rw [branch] at v
  by_cases c : get s 9 = get s 10
  · rw [ite_eq_left c] at v next
    have H : Ready e a 22 (b.setPC (b.pc+64)) :=
      ⟨pcForward pb 64 (by decide),h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
    exact ⟨f,w _ _ (v _ _ walk),ok⟩
  rw [ite_eq_right c] at v next
  have H : Ready e a 7 b.advancePC :=
    ⟨advancePcAt pb,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
  exact ⟨f,w _ _ (v _ _ walk),ok⟩

private theorem branch9 (ha : admitted e m a) {s : State} (h : Ready e a 9 s)
    {tail : List Event}
    (next : ∀ t, Ready e a (if get s 15 ≠ 8 then 19 else 11) t →
      (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e 9 :: quiet e 10 :: tail) := by
  let b := (s.setPState (AddWithCarry64 (get s 15) (~~~(8)) true).2).advancePC
  have cmp : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 15) 8 false) s = b := cmpImm _ _
  have pb : b.pc = pcAt e 10 := advancePcAt (s := s.setPState _) h.pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have w : Fragment e s b (quiet e 9) :=
    one (s := s) (i := ⟨9,by decide⟩) ha.1 loaded h.running h.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have v : Fragment e b (e.prog.evalInst (.bCond .NE 36) b) (quiet e 10) :=
    one (s := b) (i := ⟨10,by decide⟩) ha.1 loaded h.running pb rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pb,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .NE 36) b =
      if get s 15 ≠ 8 then b.setPC (b.pc+36) else b.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (get s 15) (~~~(8)) true).2 then _ else _) = _
    simp only [condNE,decide_eq_true_eq]
  rw [branch] at v
  by_cases c : get s 15 ≠ 8
  · rw [ite_eq_left c] at v next
    have H : Ready e a 19 (b.setPC (b.pc+36)) :=
      ⟨pcForward pb 36 (by decide),h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
    exact ⟨f,w _ _ (v _ _ walk),ok⟩
  rw [ite_eq_right c] at v next
  have H : Ready e a 11 b.advancePC :=
    ⟨advancePcAt pb,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
  exact ⟨f,w _ _ (v _ _ walk),ok⟩

private theorem branch14 (ha : admitted e m a) {s : State} (h : Ready e a 14 s)
    {tail : List Event}
    (next : ∀ t, Ready e a (if get s 12 ≠ get s 10 then 17 else 16) t →
      (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e 14 :: quiet e 15 :: tail) := by
  let b := (s.setPState (AddWithCarry64 (get s 12) (~~~(get s 10)) true).2).advancePC
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 12) (r 10)) s = b := cmpStep _ _ _ _
  have pb : b.pc = pcAt e 15 := advancePcAt (s := s.setPState _) h.pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have w : Fragment e s b (quiet e 14) :=
    one (s := s) (i := ⟨14,by decide⟩) ha.1 loaded h.running h.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have v : Fragment e b (e.prog.evalInst (.bCond .NE 8) b) (quiet e 15) :=
    one (s := b) (i := ⟨15,by decide⟩) ha.1 loaded h.running pb rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pb,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .NE 8) b =
      if get s 12 ≠ get s 10 then b.setPC (b.pc+8) else b.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (get s 12) (~~~(get s 10)) true).2 then _ else _) = _
    simp only [condNE,decide_eq_true_eq]
  rw [branch] at v
  by_cases c : get s 12 ≠ get s 10
  · rw [ite_eq_left c] at v next
    have H : Ready e a 17 (b.setPC (b.pc+8)) :=
      ⟨pcForward pb 8 (by decide),h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
    exact ⟨f,w _ _ (v _ _ walk),ok⟩
  rw [ite_eq_right c] at v next
  have H : Ready e a 16 b.advancePC :=
    ⟨advancePcAt pb,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
  exact ⟨f,w _ _ (v _ _ walk),ok⟩


private theorem branch11 (ha : admitted e m a) {s : State} (h : Ready e a 11 s)
    {tail : List Event}
    (next : ∀ t, Ready e a (if get s 11 = 0 then 14 else 12) t →
      (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e 11 :: tail) := by
  have v : Fragment e s (e.prog.evalInst (.cbz .W64 false (r 11) 12) s) (quiet e 11) :=
    one (s := s) (i := ⟨11,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  rw [checkZero] at v
  by_cases c : get s 11 = 0
  · rw [ite_eq_left c] at v next
    have H : Ready e a 14 (s.setPC (s.pc+12)) :=
      ⟨pcForward h.pc 12 (by decide),h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
    obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
    exact ⟨f,v _ _ walk,ok⟩
  rw [ite_eq_right c] at v next
  have H : Ready e a 12 s.advancePC :=
    ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
  exact ⟨f,v _ _ walk,ok⟩

private theorem jump (ha : admitted e m a) {s : State} (h : Ready e a i s)
    (j : Nat) (delta : BitVec 64) (hi : i < 26) (eq : instrs[i]! = .b delta)
    (dest : addr (4*i)+delta = addr (4*j))
    {tail : List Event}
    (next : ∀ t, Ready e a j t → (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e i :: tail) := by
  have v : Fragment e s (s.setPC (s.pc+delta)) (quiet e i) := by
    apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [eq]
    · rfl
    · rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have H : Ready e a j (s.setPC (s.pc+delta)) :=
    ⟨pcForward h.pc delta dest,h.running,h.mem,h.sp,h.fp,h.right,h.out,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H (fun _ => rfl)
  exact ⟨f,v _ _ walk,ok⟩


private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i n : Nat) :=
  ∀ s, Ready e a 5 s → get s 9 = addr (position m a i) → get s 10 = addr a.bytes →
    get s 11 = addr (progress m a i).skip → get s 12 = addr (progress m a i).first →
    get s 13 = addr (progress m a i).total → Runs e m a s (scan e m a i n)

private def Continue (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (tail : List Event) :=
  ∀ s, Ready e a 19 s → get s 9 = addr (position m a i) → get s 10 = addr a.bytes →
    get s 11 = addr (progress m a (i+1)).skip → get s 12 = addr (progress m a (i+1)).first →
    get s 13 = addr (progress m a (i+1)).total → get s 14 = addr (atIndex m a i) → Runs e m a s tail

private theorem resume (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (ih : Chain e m a (i+1) n) : Continue e m a i
    (readLog e 19 (atIndex m a i+0) :: quiet e 20 :: quiet e 21 :: scan e m a (i+1) n) := by
  intro s19 H19 pos size skip first total ptr
  have := (he.valid lt).1
  have hd : 0+8 ≤ lengthAt m a i := by omega
  refine putStep ha H19 15 (by decide) _ _
    (readStep ha H19 15 14 0 (atIndex m a i+0) (by decide) rfl
      (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (fun _ hj => he.within lt hd _ (addr_within_sub (he.fit lt hd) (by decide : 0+8 ≤ 8) hj))) ?_
  intro s20 H20 val20 keep20
  refine regStep ha H20 9 (by decide) (get s20 9 + get s20 15) (by decide) rfl rfl (addRegStep _ _ 9 9 15)
    (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) ?_
  intro s21 H21 val21 keep21
  refine jump ha H21 5 (-64) (by decide) rfl (by decide) ?_
  intro b B keep
  exact ih b B
    (by rw [keep,val21,keep20 _ (by decide) (by decide),pos,val20,Lantern.Reference.NodeP2pLeft.next]
        exact (BitVec.ofNat_add ..).symm)
    (by rw [keep,keep21 _ (by decide) (by decide),keep20 _ (by decide) (by decide),size])
    (by rw [keep,keep21 _ (by decide) (by decide),keep20 _ (by decide) (by decide),skip])
    (by rw [keep,keep21 _ (by decide) (by decide),keep20 _ (by decide) (by decide),first])
    (by rw [keep,keep21 _ (by decide) (by decide),keep20 _ (by decide) (by decide),total])

private theorem addLength (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8) (z : (progress m a i).skip = 0)
    {tail : List Event} (cont : Continue e m a i tail)
    {s17 : State} (H17 : Ready e a 17 s17)
    (pos : get s17 9 = addr (position m a i)) (size : get s17 10 = addr a.bytes)
    (skip : get s17 11 = addr (progress m a i).skip)
    (first : get s17 12 = addr (progress m a (i+1)).first)
    (total : get s17 13 = addr (progress m a i).total)
    (ptr : get s17 14 = addr (atIndex m a i)) :
    Runs e m a s17 (readLog e 17 (atIndex m a i+16) :: quiet e 18 :: tail) := by
  have := (he.valid lt).2.2 k
  have hd : 16+8 ≤ lengthAt m a i := by omega
  refine putStep ha H17 15 (by decide) _ _
    (readStep ha H17 15 14 16 (atIndex m a i+16) (by decide) rfl
      (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (fun _ hj => he.within lt hd _ (addr_within_sub (he.fit lt hd) (by decide : 0+8 ≤ 8) hj))) ?_
  intro s18 H18 val18 keep18
  refine regStep ha H18 13 (by decide) (get s18 13 + get s18 15) (by decide) rfl rfl (addRegStep _ _ 13 13 15)
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) ?_
  intro s19 H19 val19 keep19
  exact cont s19 H19
    (by rw [keep19 _ (by decide) (by decide),keep18 _ (by decide) (by decide),pos])
    (by rw [keep19 _ (by decide) (by decide),keep18 _ (by decide) (by decide),size])
    (by rw [keep19 _ (by decide) (by decide),keep18 _ (by decide) (by decide),skip,Lantern.Reference.NodeP2pLeft.advance,ite_eq_left k,ite_eq_left z,z])
    (by rw [keep19 _ (by decide) (by decide),keep18 _ (by decide) (by decide),first])
    (by rw [val19,keep18 _ (by decide) (by decide),total,val18,Lantern.Reference.NodeP2pLeft.advance,
          ite_eq_left k,ite_eq_left z]
        exact (BitVec.ofNat_add ..).symm)
    (by rw [keep19 _ (by decide) (by decide),keep18 _ (by decide) (by decide),ptr])

private theorem recordFirst (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8) (z : (progress m a i).skip = 0)
    {tail : List Event} (cont : Continue e m a i tail)
    {s14 : State} (H14 : Ready e a 14 s14)
    (pos : get s14 9 = addr (position m a i)) (size : get s14 10 = addr a.bytes)
    (skip : get s14 11 = addr (progress m a i).skip)
    (first : get s14 12 = addr (progress m a i).first)
    (total : get s14 13 = addr (progress m a i).total)
    (ptr : get s14 14 = addr (atIndex m a i)) :
    Runs e m a s14 (carry e m a i (readLog e 17 (atIndex m a i+16) :: quiet e 18 :: tail)) := by
  unfold carry
  refine branch14 ha H14 ?_
  intro s16 H16 keep16
  simp only [first,size,ne_eq,he.firstEq (Nat.le_of_lt lt)] at H16
  by_cases f : (progress m a i).first = a.bytes
  · rw [ite_eq_right (fun h => h f)] at H16
    rw [ite_eq_left f]
    refine regStep ha H16 12 (by decide) (get s16 9) (by decide) rfl rfl (move _ _ 9)
      (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) ?_
    intro s17 H17 val17 keep17
    exact addLength ha he lt k z cont H17
      (by rw [keep17 _ (by decide) (by decide),keep16,pos])
      (by rw [keep17 _ (by decide) (by decide),keep16,size])
      (by rw [keep17 _ (by decide) (by decide),keep16,skip])
      (by rw [val17,keep16,pos,Lantern.Reference.NodeP2pLeft.advance];simp only [k,z,f,ite_true])
      (by rw [keep17 _ (by decide) (by decide),keep16,total])
      (by rw [keep17 _ (by decide) (by decide),keep16,ptr])
  rw [ite_eq_left f] at H16
  rw [ite_eq_right f]
  exact addLength ha he lt k z cont H16
    ((keep16 _).trans pos) ((keep16 _).trans size) ((keep16 _).trans skip)
    (by rw [keep16,first,Lantern.Reference.NodeP2pLeft.advance];simp only [k,z,f,ite_true,ite_false])
    ((keep16 _).trans total) ((keep16 _).trans ptr)

private theorem consume (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    (k : kind m a i = 8) {tail : List Event} (cont : Continue e m a i tail)
    {s11 : State} (H11 : Ready e a 11 s11)
    (pos : get s11 9 = addr (position m a i)) (size : get s11 10 = addr a.bytes)
    (skip : get s11 11 = addr (progress m a i).skip)
    (first : get s11 12 = addr (progress m a i).first)
    (total : get s11 13 = addr (progress m a i).total)
    (ptr : get s11 14 = addr (atIndex m a i)) :
    Runs e m a s11 (picked e m a i tail) := by
  unfold picked
  refine branch11 ha H11 ?_
  intro s12 H12 keep12
  simp only [skip,he.skipZero (Nat.le_of_lt lt)] at H12
  by_cases z : (progress m a i).skip = 0
  · rw [ite_eq_left z] at H12
    rw [ite_eq_left z]
    exact recordFirst ha he lt k z cont H12
      ((keep12 _).trans pos) ((keep12 _).trans size) ((keep12 _).trans skip)
      ((keep12 _).trans first) ((keep12 _).trans total) ((keep12 _).trans ptr)
  rw [ite_eq_right z] at H12
  rw [ite_eq_right z]
  refine regStep ha H12 11 (by decide) (get s12 11 - 1) (by decide) rfl rfl (predStep _ _)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) ?_
  intro s13 H13 val13 keep13
  refine jump ha H13 19 24 (by decide) rfl (by decide) ?_
  intro b B keep
  have pred : addr (progress m a i).skip - 1 = addr ((progress m a i).skip-1) := by
    have eq : (progress m a i).skip = (progress m a i).skip-1+1 := by omega
    conv => lhs;rw [eq]
    rw [show addr ((progress m a i).skip-1+1) = addr ((progress m a i).skip-1)+1 from BitVec.ofNat_add ..]
    bv_omega
  have upd : progress m a (i+1) =
      ⟨(progress m a i).skip-1,(progress m a i).first,(progress m a i).total⟩ := by
    rw [Lantern.Reference.NodeP2pLeft.advance];simp only [k,z,ite_true,ite_false]
  exact cont b B
    (by rw [keep,keep13 _ (by decide) (by decide),keep12,pos])
    (by rw [keep,keep13 _ (by decide) (by decide),keep12,size])
    (by rw [keep,val13,keep12,skip,pred,upd])
    (by rw [keep,keep13 _ (by decide) (by decide),keep12,first,upd])
    (by rw [keep,keep13 _ (by decide) (by decide),keep12,total,upd])
    (by rw [keep,keep13 _ (by decide) (by decide),keep12,ptr])


private theorem inspect (ha : admitted e m a) (he : Entry m a) (lt : i < count m a)
    {tail : List Event} (cont : Continue e m a i tail)
    {s7 : State} (H7 : Ready e a 7 s7)
    (pos : get s7 9 = addr (position m a i)) (size : get s7 10 = addr a.bytes)
    (skip : get s7 11 = addr (progress m a i).skip)
    (first : get s7 12 = addr (progress m a i).first)
    (total : get s7 13 = addr (progress m a i).total) :
    Runs e m a s7 (classify e m a i tail) := by
  unfold classify
  refine regStep ha H7 14 (by decide) (get s7 0 + get s7 9) (by decide) rfl rfl (addRegStep _ _ 14 0 9)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) ?_
  intro s8 H8 val8 keep8
  have ptr : get s8 14 = addr (atIndex m a i) := by
    rw [val8,H7.right,pos];exact (BitVec.ofNat_add ..).symm
  have := (he.valid lt).1
  have hd : 8+8 ≤ lengthAt m a i := by omega
  refine putStep ha H8 15 (by decide) _ _
    (readStep ha H8 15 14 8 (atIndex m a i+8) (by decide) rfl
      (by rw [ptr];exact (BitVec.ofNat_add ..).symm)
      (fun _ hj => he.within lt hd _ (addr_within_sub (he.fit lt hd) (by decide : 0+8 ≤ 8) hj))) ?_
  intro s9 H9 val9 keep9
  refine branch9 ha H9 ?_
  intro s11 H11 keep11
  have x : get s9 15 = addr (kind m a i) := val9
  simp only [x,ne_eq,kindEq] at H11
  by_cases k : kind m a i = 8
  · rw [ite_eq_right (fun h => h k)] at H11
    rw [ite_eq_left k]
    exact consume ha he lt k cont H11
      (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),pos])
      (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),size])
      (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),skip])
      (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),first])
      (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),total])
      (by rw [keep11,keep9 _ (by decide) (by decide),ptr])
  rw [ite_eq_left k] at H11
  rw [ite_eq_right k]
  have eq : progress m a (i+1) = progress m a i := by
    rw [Lantern.Reference.NodeP2pLeft.advance];simp only [k,ite_false]
  exact cont s11 H11
    (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),pos])
    (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),size])
    (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),skip,eq])
    (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),first,eq])
    (by rw [keep11,keep9 _ (by decide) (by decide),keep8 _ (by decide) (by decide),total,eq])
    (by rw [keep11,keep9 _ (by decide) (by decide),ptr])

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat) (sum : i+n = count m a) :
    Chain e m a i n := by
  induction n generalizing i with
  | zero =>
    have eq : i = count m a := by omega
    subst i
    intro s h pos size skip first total
    rw [scan]
    refine branch5 ha h ?_
    intro t T keep
    have eq : get s 9 = get s 10 := by rw [pos,size,he.last]
    rw [ite_eq_left eq] at T
    exact finish ha he T ((keep _).trans first) ((keep _).trans total)
  | succ n ih =>
    intro s h pos size skip first total
    have lt : i < count m a := by omega
    rw [scan]
    refine branch5 ha h ?_
    intro t T keep
    have ne : get s 9 ≠ get s 10 := by rw [pos,size,ne_eq,he.atEnd (Nat.le_of_lt lt)];omega
    rw [ite_eq_right ne] at T
    exact inspect ha he lt (resume ha he lt (ih (i+1) (by omega))) T
      ((keep _).trans pos) ((keep _).trans size) ((keep _).trans skip)
      ((keep _).trans first) ((keep _).trans total)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have db : get s0 0 = addr a.table := ha.2.argRegs 0 (by simp [argsList])
  have H0 : Ready e a 0 s0 :=
    ⟨pc,ha.2.running,rfl,rfl,rfl,db,
      ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have query : get s0 1 = addr a.query := ha.2.argRegs 1 (by simp [argsList])
  have accepted : get s0 2 = addr a.accepted := ha.2.argRegs 2 (by simp [argsList])
  unfold footprint
  refine putStep ha H0 10 (by decide) _ _
    (readStep ha H0 10 1 0 a.query (by decide) rfl (by rw [query];exact BitVec.add_zero _)
      (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 0+8 ≤ 8) hj)))) ?_
  intro s1 H1 val1 keep1
  refine putStep ha H1 11 (by decide) _ _
    (readStep ha H1 11 2 0 a.accepted (by decide) rfl
      (by rw [keep1 _ (by decide) (by decide),accepted];exact BitVec.add_zero _)
      (fun _ hj => Or.inr (Or.inr (addr_within_sub he.acceptedFit (by decide : 0+8 ≤ 8) hj)))) ?_
  intro s2 H2 val2 keep2
  refine regStep ha H2 9 (by decide) (0) (by decide) rfl rfl (movZStep _ _ 9 0)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) ?_
  intro s3 H3 val3 keep3
  refine regStep ha H3 12 (by decide) (get s3 10) (by decide) rfl rfl (move _ _ 10)
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) ?_
  intro s4 H4 val4 keep4
  refine regStep ha H4 13 (by decide) (0) (by decide) rfl rfl (movZStep _ _ 13 0)
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) ?_
  intro s5 H5 val5 keep5
  exact loop ha he (count m a) 0 (Nat.zero_add _) s5 H5
    (by rw [keep5 _ (by decide) (by decide),keep4 _ (by decide) (by decide),val3];rfl)
    (by rw [keep5 _ (by decide) (by decide),keep4 _ (by decide) (by decide),keep3 _ (by decide) (by decide),keep2 _ (by decide) (by decide),val1,he.bytesEq])
    (by rw [keep5 _ (by decide) (by decide),keep4 _ (by decide) (by decide),keep3 _ (by decide) (by decide),val2,he.takenEq,start he])
    (by rw [keep5 _ (by decide) (by decide),val4,keep3 _ (by decide) (by decide),keep2 _ (by decide) (by decide),val1,he.bytesEq,start he])
    (by rw [val5,start he];rfl)

private def permitted (_m : Lantern.Reference.Memory) (a : Args) (x : DataAccess) : Prop :=
  ∀ j, j < x.bytes → if x.write then Within a.out 16 (x.address + addr j)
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
    (h : Safe e m a l fuel) (i p : Nat) (fit : Fits p 8) (ok : ∀ q, Within p 8 q → Within a.out 16 q) :
    Safe e m a (wr e i p :: l) (fuel+1) := by
  apply h.add i [⟨true,addr p,8⟩]
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  exact ok _ (wordWithin fit hj)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e m a (footprint e m a) (stepBound m a) := by
  have nil : Safe e m a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have aux (n i : Nat) (le : i+n ≤ count m a) : Safe e m a (scan e m a i n) (17*n+6) := by
    induction n generalizing i with
    | zero =>
      rw [scan]
      have a1 := ((nil.skip 25).skip 24).write 23 (a.out+8) he.outFit8 (by intros;unfold Within at *;omega)
      have a2 := a1.write 22 a.out he.outFit (by intros;unfold Within at *;omega)
      exact ((a2.skip 6).skip 5)
    | succ n ih =>
      rw [scan,classify]
      have lt : i < count m a := by omega
      have low := (he.valid lt).1
      have allowed (d : Nat) (hd : d+8 ≤ lengthAt m a i) (j : Nat) (hj : j < 8) :
          Readable a (addr (atIndex m a i+d)+addr j) := he.within lt hd _ (wordWithin (he.fit lt hd) hj)
      have next := ((((ih (i+1) (by omega)).skip 21).skip 20).read 19 _ (allowed 0 (by omega)))
      by_cases k : kind m a i = 8
      · rw [ite_eq_left k,picked]
        by_cases z : (progress m a i).skip = 0
        · rw [ite_eq_left z,carry]
          have := (he.valid lt).2.2 k
          have sum := ((next.skip 18).read 17 _ (allowed 16 (by omega)))
          by_cases eq : (progress m a i).first = a.bytes
          · rw [ite_eq_left eq]
            have ok := ((((((((((sum.skip 16).skip 15).skip 14).skip 11).skip 10).skip 9).read 8 _ (allowed 8 (by omega))).skip 7).skip 6).skip 5)
            exact ⟨ok.sp,ok.silent,ok.accesses,Nat.le_trans ok.steps (by omega)⟩
          · rw [ite_eq_right eq]
            have ok := (((((((((sum.skip 15).skip 14).skip 11).skip 10).skip 9).read 8 _ (allowed 8 (by omega))).skip 7).skip 6).skip 5)
            exact ⟨ok.sp,ok.silent,ok.accesses,Nat.le_trans ok.steps (by omega)⟩
        · rw [ite_eq_right z]
          have ok := (((((((((next.skip 13).skip 12).skip 11).skip 10).skip 9).read 8 _ (allowed 8 (by omega))).skip 7).skip 6).skip 5)
          exact ⟨ok.sp,ok.silent,ok.accesses,Nat.le_trans ok.steps (by omega)⟩
      · rw [ite_eq_right k]
        have ok := ((((((next.skip 10).skip 9).read 8 _ (allowed 8 (by omega))).skip 7).skip 6).skip 5)
        exact ⟨ok.sp,ok.silent,ok.accesses,Nat.le_trans ok.steps (by omega)⟩
  have le : count m a ≤ a.bytes := he.base.prefix.le
  have c := ((((aux (count m a) 0 (by omega)).skip 4).skip 3).skip 2).read 1 a.accepted
    (fun _ hj => Or.inr (Or.inr (wordWithin he.acceptedFit hj)))
  have done := c.read 0 a.query (fun _ hj => Or.inr (Or.inl (wordWithin he.queryFit hj)))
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
    (he : Entry m₁ a) (he' : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  obtain ⟨size,pos,k⟩ := positionsAgree he (m' := m₂) he' (fun p h => hm p h (fun n => n))
  have aux (n i : Nat) (le : i+n ≤ count m₁ a) : scan e₁ m₁ a i n = scan e₂ m₂ a i n := by
    induction n generalizing i with
    | zero => simp only [scan,readLog,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ n ih =>
      have lt : i < count m₁ a := by omega
      obtain ⟨p,g⟩ := pos i (by omega)
      rw [scan,scan,ih (i+1) (by omega)]
      simp only [classify,picked,carry,p,g,k i lt,readLog,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  unfold footprint
  rw [aux (count m₁ a) 0 (by omega),size]
  simp only [readLog,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ he₂ hp hm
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

abbrev ControlTrace := Lantern.Reference.NodeP2pLeft.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ he₂ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2100000, 0x2100008, 0x2100010, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_ : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 104 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write
      2 (addr sampleArgs.accepted)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 104
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 104 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 104),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 104 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 104 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 104))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel) | exact ⟨0,⟨rfl,by intro i hi;omega⟩,by intro i hi;omega⟩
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
      change Within sampleArgs.out 16 q at hq
      simp only [Within,sampleArgs] at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 104 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Readable sampleArgs q at hq
      simp only [Readable,sampleArgs,Within] at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Within sampleArgs.out 16 q at hq
      simp only [Within,sampleArgs] at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NodeP2pLeft
