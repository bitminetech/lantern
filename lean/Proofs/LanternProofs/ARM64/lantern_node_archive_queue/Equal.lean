import LanternReference.NodeArchiveQueue
import LanternModels.ARM64.lantern_node_archive_queueImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_archive_queue

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeArchiveQueue
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 31

abbrev words := lantern_node_archive_queue.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)

def instrs : Array Instr :=
  #[readField 9 0 0,
    readField 10 0 8,
    readField 11 0 16,
    readField 12 0 24,
    publish 10 1 0,
    lsr 10 9 13,
    regOp .SUBS .xzr (r 10) (r 11),
    .condSelect .W64 .CSEL (r 12) (r 12) .xzr .EQ,
    publish 10 1 8,
    publish 12 1 16,
    movZ 10 4,
    movZ 11 5,
    .addSubImm .W64 .SUBS .xzr (r 12) 0 false,
    .condSelect .W64 .CSEL (r 10) (r 10) (r 11) .EQ,
    publish 10 1 24,
    publish 9 1 32,
    movZ 10 0,
    publish 10 1 40,
    readField 9 0 32,
    publish 9 1 48,
    readField 9 0 40,
    publish 9 1 56,
    readField 9 0 48,
    publish 9 1 64,
    readField 9 0 56,
    publish 9 1 72,
    publish 10 1 80,
    publish 10 1 88,
    publish 10 1 96,
    movZ 0 0,
    retInst]

theorem decoded (i : Fin 31) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 124
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 ((spec).readable m a) ((spec).writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 31} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by exact i.isLt⟩]
  have ix : i.val < (words).size := by exact i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (readField dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, readField, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  <;> rfl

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
  have hsize : e.prog.code.length = 124 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 124 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 31}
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


private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem incStep (p : Program) (s : State) (j b : Nat) :
    p.evalInst (immOp .ADD j b 128) s = (put s j (get s b + 128)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
    State.readReg,addWithCarry64_false_res]


private def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.state.sp,[],none⟩

private def rd (e : Env) (i p len : Nat) : Event := ⟨pcAt e i,e.state.sp,[⟨false,addr p,len⟩],none⟩
private def wr (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (n i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  loaded : e.prog.CodeLoaded s.mem
  args : ∀ j, j < 2 → get s j = get e.state j
  read : ∀ p, Readable a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  filled : n = 0 ∧ (∀ p, s.mem.read8 p = m p) ∨ Filled m a n s.mem.read8

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    (spec).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {n i : Nat}

private theorem Ready.advance (h : Ready e m a n i s) (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 13)
    (v : BitVec 64) : Ready e m a n (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.sp,h.fp,?_,h.loaded,?_,h.read,h.write,h.filled⟩
  · intro r l u
    rw [getNext,getPutOther _ _ _ _ (apartReg l u (by omega : j < 18)),h.saved r l u]
  intro r hr
  have ne : BitVec.ofNat 5 r ≠ BitVec.ofNat 5 j := by
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at this
    omega
  rw [getNext,getPutOther _ _ _ _ ne,h.args r hr]

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 31)
    (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 13) (v : BitVec 64)
    (nr : isReturn (instrs)[i]! = false) (nc : isCall (instrs)[i]! = false)
    (cpu : e.prog.evalInst (instrs)[i]! s = (put s j v).advancePC)
    (acc : List DataAccess)
    (obs : event (instrs)[i]! s = ⟨pcAt e i,e.state.sp,acc,none⟩)
    (log : List Event) (next : ∀ t, Ready e m a n (i+1) t → t.mem = s.mem → get t j = v → t.pstate = s.pstate →
      (∀ b, b < 31 → b ≠ j → get t b = get s b) → Runs e m a t log) :
    Runs e m a s (⟨pcAt e i,e.state.sp,acc,none⟩::log) := by
  have same (b : Nat) (hb : b < 31) (hne : b ≠ j) :
      get (put s j v).advancePC b = get s b := by
    have ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 j := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne]
  obtain ⟨f,walk,rest⟩ := next _ (h.advance j lo hi v) rfl (by
    rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]) rfl same
  exact ⟨f,one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc nr nc cpu obs _ _ walk,rest⟩


private theorem store (ha : admitted e m a) (he : Entry m a) (h : Ready e m a n i s)
    (src base : Nat) (d : Nat) (filled : Filled m a n s.mem.read8) (hn : n < 13) (hi : i < 31) (fetchOp : (instrs)[i]! = publish src base (addr d))
    (ptr : get s base + addr d = addr (cell a n)) (val : get s src = addr (value m a n))
    (log : List Event)
    (next : ∀ t, Ready e m a (n+1) (i+1) t → (∀ j, get t j = get s j) → Filled m a (n+1) t.mem.read8 → Runs e m a t log) :
    Runs e m a s (wr e i (cell a n)::log) := by
  let v := addr (value m a n)
  let post := s.mem.write64 (addr (cell a n)) v
  let t := (s.setMem post).advancePC
  have hf := he.wordFit hn
  have dest : get s base + addr d = addr (cell a n) := by
    exact ptr
  have perm : s.mem.canWrite (get s base + addr d) 8 = true := by
    rw [dest]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (offsetWrite hn
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  have step : Fragment e s t (wr e i (cell a n)) := by
    apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals rw [fetchOp]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ perm,dest,val]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) dest,rfl⟩
  have ht : Ready e m a (n+1) (i+1) t := by
    refine ⟨advancePcAt (s := s.setMem post) h.pc,h.running,h.sp,h.fp,h.saved,?_,h.args,?_,?_,?_⟩
    · exact codeAfterStore ha.1 hf v (fun q hq => ha.2.dataApart q (offsetWrite hn hq)) h.loaded
    · intro p hp
      have hr := h.read p hp
      change post.canRead p 1 = true
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hl : s.mem.isLazyFree p = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr (cell a n)) p v hl]
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp
    · exact Or.inr (filled.next (m'' := post.read8) he hn
        ⟨valueLt m a _,(readLE_write64 s.mem _ v hf).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
        (read8_write64_outside s.mem _ hf v))
  obtain ⟨f,walk,rest⟩ := next t ht (fun _ => rfl) (ht.filled.resolve_left (by omega))
  exact ⟨f,step _ _ walk,rest⟩

private theorem Ready.arg (h : Ready e m a n i s) (ha : admitted e m a) (j : Nat)
    (hj : j < 2) : get s j = addr ((argsList a)[j]'hj) :=
  (h.args j hj).trans (ha.2.argRegs j hj)

private theorem Ready.readWord (h : Ready e m a n i s) {p : Nat}
    (fit : Fits p 8) (allow : ∀ q, Within p 8 q → Readable a q) :
    s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  refine ⟨canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (allow _ (addr_within_sub fit
    (by decide : 0+8 ≤ 8) hj))),?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 31)
    (hz : (instrs)[i]! = movZ 0 status) (hr : (instrs)[i+1]! = retInst)
    (s : State) (ps : s.pc = pcAt e i) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j)
    (hc : e.prog.CodeLoaded s.mem)
    (post : result m a (status.zeroExtend 64).toNat s.mem.read8 ∧
      (∀ p, ¬Writable a p → s.mem.read8 p = m p)) :
    Runs e m a s [quiet e i,quiet e (i+1)] := by
  let d := (put s 0 (status.zeroExtend 64)).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (i+1) := advancePcAt (s := put s 0 (status.zeroExtend 64)) ps
  have w : Fragment e s d (quiet e i) := by
    apply one (i := ⟨i,by omega⟩) ha.1 hc run ps
    all_goals rw [hz]
    · rfl
    · rfl
    · exact movZStep _ _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨ps,sp,rfl,rfl⟩
  have keep (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get d j = get e.state j := by
    unfold d
    rw [getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),saved j lo up]
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,keep 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨i+1,hi⟩) ha.1 hc pd
  rw [hr] at hit
  have tail := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) run
    hit (by rfl) (by rw [last];exact run)
  have obs : e.mkEvent retInst d = quiet e (i+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  rw [last,obs] at tail
  refine ⟨f,w _ _ tail,⟨⟨rfl,sp,?_,keep 18 (by decide) (by decide)⟩,fp⟩,?_⟩
  · intro j lo up
    exact keep j (by omega) (by omega)
  · have value : get f 0 = status.zeroExtend 64 := by
      unfold f d; rw [getPc,getNext,getPutSame _ _ _ (by decide)]
    rw [value]
    exact post




private theorem thenRun {e : Env} {a : Args} {m : Lantern.Reference.Memory} {b t : State}
    {ev : Event} {l : List Event} (st : Fragment e b t ev) (rest : Runs e m a t l) :
    Runs e m a b (ev :: l) := by
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,st _ _ walk,post⟩


private theorem Ready.flags (h : Ready e m a n i s) (p : PState) :
    Ready e m a n (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.args,h.read,h.write,h.filled⟩

private theorem silent (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 31)
    {t : State} (op : Instr) (dec : (instrs)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (obs : event op s = quiet e i) : Fragment e s t (quiet e i) := by
  apply one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [dec];assumption


def footprint (e : Env) (a : Args) : List Event :=
  [rd e 0 (a.view+0) 8,rd e 1 (a.view+8) 8,rd e 2 (a.view+16) 8,rd e 3 (a.view+24) 8,
   wr e 4 (a.out+0),quiet e 5,quiet e 6,quiet e 7,
   wr e 8 (a.out+8),wr e 9 (a.out+16),quiet e 10,quiet e 11,
   quiet e 12,quiet e 13,wr e 14 (a.out+24),wr e 15 (a.out+32),
   quiet e 16,wr e 17 (a.out+40),rd e 18 (a.view+32) 8,wr e 19 (a.out+48),
   rd e 20 (a.view+40) 8,wr e 21 (a.out+56),rd e 22 (a.view+48) 8,wr e 23 (a.out+64),
   rd e 24 (a.view+56) 8,wr e 25 (a.out+72),wr e 26 (a.out+80),wr e 27 (a.out+88),
   wr e 28 (a.out+96),quiet e 29,quiet e 30]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2,.inl ⟨rfl,h.memory⟩⟩



  have M0 : s0.mem.read8 = m := funext h.memory
  have c0 : Filled m a 0 s0.mem.read8 := by rw [M0];exact empty ..
  have ptr0 : get s0 0 + addr 0 = addr (a.view+0) := by
    rw [show get s0 0 = addr a.view from H0.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read0 := H0.readWord (show Fits (a.view+0) 8 from he.input (by decide : 0 < 8))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H0 (by decide) 9 (by decide) (by decide) (word m a 0) rfl rfl ?_
    [⟨false,addr (a.view+0),8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 0)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2]
    rw [show u64At s0.mem.read8 (a.view+0) = u64At m (a.view+0) from c0.input he (by decide : 0 < 8)] <;> rfl
  intro s1 H1 mem1 R1_9 _ keep1
  have c1 : Filled m a 0 s1.mem.read8 := by rw [mem1];exact c0
  have ptr1 : get s1 0 + addr 8 = addr (a.view+8) := by
    rw [show get s1 0 = addr a.view from H1.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read1 := H1.readWord (show Fits (a.view+8) 8 from he.input (by decide : 1 < 8))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H1 (by decide) 10 (by decide) (by decide) (word m a 1) rfl rfl ?_
    [⟨false,addr (a.view+8),8⟩] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr1,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 8)) s1 = _
    rw [loadField _ _ _ _ _ (by rw [ptr1];exact read1.1),ptr1,read1.2]
    rw [show u64At s1.mem.read8 (a.view+8) = u64At m (a.view+8) from c1.input he (by decide : 1 < 8)] <;> rfl
  intro s2 H2 mem2 R2_10 _ keep2
  have c2 : Filled m a 0 s2.mem.read8 := by rw [mem2];exact c1
  have R2_9 : get s2 9 = word m a 0 := (keep2 _ (by decide) (by decide)).trans R1_9
  have ptr2 : get s2 0 + addr 16 = addr (a.view+16) := by
    rw [show get s2 0 = addr a.view from H2.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read2 := H2.readWord (show Fits (a.view+16) 8 from he.input (by decide : 2 < 8))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H2 (by decide) 11 (by decide) (by decide) (word m a 2) rfl rfl ?_
    [⟨false,addr (a.view+16),8⟩] (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr2,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 0 (addr 16)) s2 = _
    rw [loadField _ _ _ _ _ (by rw [ptr2];exact read2.1),ptr2,read2.2]
    rw [show u64At s2.mem.read8 (a.view+16) = u64At m (a.view+16) from c2.input he (by decide : 2 < 8)] <;> rfl
  intro s3 H3 mem3 R3_11 _ keep3
  have c3 : Filled m a 0 s3.mem.read8 := by rw [mem3];exact c2
  have R3_9 : get s3 9 = word m a 0 := (keep3 _ (by decide) (by decide)).trans R2_9
  have R3_10 : get s3 10 = word m a 1 := (keep3 _ (by decide) (by decide)).trans R2_10
  have ptr3 : get s3 0 + addr 24 = addr (a.view+24) := by
    rw [show get s3 0 = addr a.view from H3.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read3 := H3.readWord (show Fits (a.view+24) 8 from he.input (by decide : 3 < 8))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H3 (by decide) 12 (by decide) (by decide) (word m a 3) rfl rfl ?_
    [⟨false,addr (a.view+24),8⟩] (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr3,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 12 0 (addr 24)) s3 = _
    rw [loadField _ _ _ _ _ (by rw [ptr3];exact read3.1),ptr3,read3.2]
    rw [show u64At s3.mem.read8 (a.view+24) = u64At m (a.view+24) from c3.input he (by decide : 3 < 8)] <;> rfl
  intro s4 H4 mem4 R4_12 _ keep4
  have c4 : Filled m a 0 s4.mem.read8 := by rw [mem4];exact c3
  have R4_9 : get s4 9 = word m a 0 := (keep4 _ (by decide) (by decide)).trans R3_9
  have R4_10 : get s4 10 = word m a 1 := (keep4 _ (by decide) (by decide)).trans R3_10
  have R4_11 : get s4 11 = word m a 2 := (keep4 _ (by decide) (by decide)).trans R3_11
  have W4 : get s4 10 = addr (value m a 0) := by
    rw [R4_10]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H4 10 1 0 c4 (by decide) (by decide) rfl ?_ W4 _ ?_
  · rw [show get s4 1 = addr a.out from H4.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s5 H5 keep5 c5
  have R5_9 : get s5 9 = word m a 0 := (keep5 9).trans R4_9
  have R5_11 : get s5 11 = word m a 2 := (keep5 11).trans R4_11
  have R5_12 : get s5 12 = word m a 3 := (keep5 12).trans R4_12
  refine register ha H5 (by decide) 10 (by decide) (by decide) (segment m a) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 10 9 13) s5 = _
    rw [lsrStep _ _ 10 9 13 (by decide)]
    change (put s5 10 (get s5 9 >>> 13)).advancePC = _
    rw [R5_9] <;> rfl
  intro s6 H6 mem6 R6_10 _ keep6
  have c6 : Filled m a 1 s6.mem.read8 := by rw [mem6];exact c5
  have R6_9 : get s6 9 = word m a 0 := (keep6 _ (by decide) (by decide)).trans R5_9
  have R6_11 : get s6 11 = word m a 2 := (keep6 _ (by decide) (by decide)).trans R5_11
  have R6_12 : get s6 12 = word m a 3 := (keep6 _ (by decide) (by decide)).trans R5_12
  let s7 := (s6.setPState (AddWithCarry64 (segment m a) (~~~(word m a 2)) true).2).advancePC
  have H7 : Ready e m a 1 7 s7 := H6.flags _
  have S6 : e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 11)) s6 = s7 := by
    rw [cmpStep,R6_10,R6_11]
  refine thenRun (silent ha H6 (by decide) _ rfl rfl rfl S6
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)) ?_
  have C7 : ConditionHolds .EQ s7.pstate = decide ((segment m a) = (word m a 2)) := condEQ _ _
  have c7 : Filled m a 1 s7.mem.read8 := c6
  have R7_9 : get s7 9 = word m a 0 := R6_9
  have R7_11 : get s7 11 = word m a 2 := R6_11
  have R7_12 : get s7 12 = word m a 3 := R6_12
  have R7_10 : get s7 10 = segment m a := R6_10
  refine register ha H7 (by decide) 12 (by decide) (by decide) (offset m a) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) _ ?_
  · change (put s7 12 (if ConditionHolds .EQ s7.pstate then get s7 12 else 0)).advancePC = _
    rw [C7,R7_12]
    simp only [decide_eq_true_eq] <;> rfl
  intro s8 H8 mem8 R8_12 _ keep8
  have c8 : Filled m a 1 s8.mem.read8 := by rw [mem8];exact c7
  have R8_9 : get s8 9 = word m a 0 := (keep8 _ (by decide) (by decide)).trans R7_9
  have R8_10 : get s8 10 = segment m a := (keep8 _ (by decide) (by decide)).trans R7_10
  have W8 : get s8 10 = addr (value m a 1) := by
    rw [R8_10]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H8 10 1 8 c8 (by decide) (by decide) rfl ?_ W8 _ ?_
  · rw [show get s8 1 = addr a.out from H8.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s9 H9 keep9 c9
  have R9_9 : get s9 9 = word m a 0 := (keep9 9).trans R8_9
  have R9_12 : get s9 12 = offset m a := (keep9 12).trans R8_12
  have W9 : get s9 12 = addr (value m a 2) := by
    rw [R9_12]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H9 12 1 16 c9 (by decide) (by decide) rfl ?_ W9 _ ?_
  · rw [show get s9 1 = addr a.out from H9.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s10 H10 keep10 c10
  have R10_9 : get s10 9 = word m a 0 := (keep10 9).trans R9_9
  have R10_12 : get s10 12 = offset m a := (keep10 12).trans R9_12
  refine register ha H10 (by decide) 10 (by decide) (by decide) (4) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 10 4
  intro s11 H11 mem11 R11_10 _ keep11
  have c11 : Filled m a 3 s11.mem.read8 := by rw [mem11];exact c10
  have R11_9 : get s11 9 = word m a 0 := (keep11 _ (by decide) (by decide)).trans R10_9
  have R11_12 : get s11 12 = offset m a := (keep11 _ (by decide) (by decide)).trans R10_12
  refine register ha H11 (by decide) 11 (by decide) (by decide) (5) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 11 5
  intro s12 H12 mem12 R12_11 _ keep12
  have c12 : Filled m a 3 s12.mem.read8 := by rw [mem12];exact c11
  have R12_9 : get s12 9 = word m a 0 := (keep12 _ (by decide) (by decide)).trans R11_9
  have R12_12 : get s12 12 = offset m a := (keep12 _ (by decide) (by decide)).trans R11_12
  have R12_10 : get s12 10 = 4 := (keep12 _ (by decide) (by decide)).trans R11_10
  let s13 := (s12.setPState (AddWithCarry64 (offset m a) (~~~(0)) true).2).advancePC
  have H13 : Ready e m a 3 13 s13 := H12.flags _
  have S12 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 12) 0 false) s12 = s13 := by
    change (s12.setPState (AddWithCarry64 (get s12 12) (~~~0) true).2).advancePC = _
    rw [R12_12]
  refine thenRun (silent ha H12 (by decide) _ rfl rfl rfl S12
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)) ?_
  have C13 : ConditionHolds .EQ s13.pstate = decide ((offset m a) = (0)) := condEQ _ _
  have c13 : Filled m a 3 s13.mem.read8 := c12
  have R13_9 : get s13 9 = word m a 0 := R12_9
  have R13_12 : get s13 12 = offset m a := R12_12
  have R13_10 : get s13 10 = 4 := R12_10
  have R13_11 : get s13 11 = 5 := R12_11
  refine register ha H13 (by decide) 10 (by decide) (by decide) (transition m a 3) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) _ ?_
  · change (put s13 10 (if ConditionHolds .EQ s13.pstate then get s13 10 else get s13 11)).advancePC = _
    rw [C13,R13_10,R13_11]
    simp only [decide_eq_true_eq] <;> rfl
  intro s14 H14 mem14 R14_10 _ keep14
  have c14 : Filled m a 3 s14.mem.read8 := by rw [mem14];exact c13
  have R14_9 : get s14 9 = word m a 0 := (keep14 _ (by decide) (by decide)).trans R13_9
  have R14_12 : get s14 12 = offset m a := (keep14 _ (by decide) (by decide)).trans R13_12
  have W14 : get s14 10 = addr (value m a 3) := by
    rw [R14_10]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H14 10 1 24 c14 (by decide) (by decide) rfl ?_ W14 _ ?_
  · rw [show get s14 1 = addr a.out from H14.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s15 H15 keep15 c15
  have R15_9 : get s15 9 = word m a 0 := (keep15 9).trans R14_9
  have R15_12 : get s15 12 = offset m a := (keep15 12).trans R14_12
  have R15_10 : get s15 10 = transition m a 3 := (keep15 10).trans R14_10
  have W15 : get s15 9 = addr (value m a 4) := by
    rw [R15_9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H15 9 1 32 c15 (by decide) (by decide) rfl ?_ W15 _ ?_
  · rw [show get s15 1 = addr a.out from H15.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s16 H16 keep16 c16
  have R16_12 : get s16 12 = offset m a := (keep16 12).trans R15_12
  have R16_10 : get s16 10 = transition m a 3 := (keep16 10).trans R15_10
  refine register ha H16 (by decide) 10 (by decide) (by decide) (0) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 10 0
  intro s17 H17 mem17 R17_10 _ keep17
  have c17 : Filled m a 5 s17.mem.read8 := by rw [mem17];exact c16
  have R17_12 : get s17 12 = offset m a := (keep17 _ (by decide) (by decide)).trans R16_12
  have W17 : get s17 10 = addr (value m a 5) := by
    rw [R17_10]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H17 10 1 40 c17 (by decide) (by decide) rfl ?_ W17 _ ?_
  · rw [show get s17 1 = addr a.out from H17.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s18 H18 keep18 c18
  have R18_12 : get s18 12 = offset m a := (keep18 12).trans R17_12
  have R18_10 : get s18 10 = 0 := (keep18 10).trans R17_10
  have ptr18 : get s18 0 + addr 32 = addr (a.view+32) := by
    rw [show get s18 0 = addr a.view from H18.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read18 := H18.readWord (show Fits (a.view+32) 8 from he.input (by decide : 4 < 8))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H18 (by decide) 9 (by decide) (by decide) (word m a 4) rfl rfl ?_
    [⟨false,addr (a.view+32),8⟩] (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr18,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 32)) s18 = _
    rw [loadField _ _ _ _ _ (by rw [ptr18];exact read18.1),ptr18,read18.2]
    rw [show u64At s18.mem.read8 (a.view+32) = u64At m (a.view+32) from c18.input he (by decide : 4 < 8)] <;> rfl
  intro s19 H19 mem19 R19_9 _ keep19
  have c19 : Filled m a 6 s19.mem.read8 := by rw [mem19];exact c18
  have R19_12 : get s19 12 = offset m a := (keep19 _ (by decide) (by decide)).trans R18_12
  have R19_10 : get s19 10 = 0 := (keep19 _ (by decide) (by decide)).trans R18_10
  have W19 : get s19 9 = addr (value m a 6) := by
    rw [R19_9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H19 9 1 48 c19 (by decide) (by decide) rfl ?_ W19 _ ?_
  · rw [show get s19 1 = addr a.out from H19.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s20 H20 keep20 c20
  have R20_12 : get s20 12 = offset m a := (keep20 12).trans R19_12
  have R20_10 : get s20 10 = 0 := (keep20 10).trans R19_10
  have ptr20 : get s20 0 + addr 40 = addr (a.view+40) := by
    rw [show get s20 0 = addr a.view from H20.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read20 := H20.readWord (show Fits (a.view+40) 8 from he.input (by decide : 5 < 8))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H20 (by decide) 9 (by decide) (by decide) (word m a 5) rfl rfl ?_
    [⟨false,addr (a.view+40),8⟩] (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr20,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 40)) s20 = _
    rw [loadField _ _ _ _ _ (by rw [ptr20];exact read20.1),ptr20,read20.2]
    rw [show u64At s20.mem.read8 (a.view+40) = u64At m (a.view+40) from c20.input he (by decide : 5 < 8)] <;> rfl
  intro s21 H21 mem21 R21_9 _ keep21
  have c21 : Filled m a 7 s21.mem.read8 := by rw [mem21];exact c20
  have R21_12 : get s21 12 = offset m a := (keep21 _ (by decide) (by decide)).trans R20_12
  have R21_10 : get s21 10 = 0 := (keep21 _ (by decide) (by decide)).trans R20_10
  have W21 : get s21 9 = addr (value m a 7) := by
    rw [R21_9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H21 9 1 56 c21 (by decide) (by decide) rfl ?_ W21 _ ?_
  · rw [show get s21 1 = addr a.out from H21.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s22 H22 keep22 c22
  have R22_12 : get s22 12 = offset m a := (keep22 12).trans R21_12
  have R22_10 : get s22 10 = 0 := (keep22 10).trans R21_10
  have ptr22 : get s22 0 + addr 48 = addr (a.view+48) := by
    rw [show get s22 0 = addr a.view from H22.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read22 := H22.readWord (show Fits (a.view+48) 8 from he.input (by decide : 6 < 8))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H22 (by decide) 9 (by decide) (by decide) (word m a 6) rfl rfl ?_
    [⟨false,addr (a.view+48),8⟩] (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr22,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 48)) s22 = _
    rw [loadField _ _ _ _ _ (by rw [ptr22];exact read22.1),ptr22,read22.2]
    rw [show u64At s22.mem.read8 (a.view+48) = u64At m (a.view+48) from c22.input he (by decide : 6 < 8)] <;> rfl
  intro s23 H23 mem23 R23_9 _ keep23
  have c23 : Filled m a 8 s23.mem.read8 := by rw [mem23];exact c22
  have R23_12 : get s23 12 = offset m a := (keep23 _ (by decide) (by decide)).trans R22_12
  have R23_10 : get s23 10 = 0 := (keep23 _ (by decide) (by decide)).trans R22_10
  have W23 : get s23 9 = addr (value m a 8) := by
    rw [R23_9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H23 9 1 64 c23 (by decide) (by decide) rfl ?_ W23 _ ?_
  · rw [show get s23 1 = addr a.out from H23.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s24 H24 keep24 c24
  have R24_12 : get s24 12 = offset m a := (keep24 12).trans R23_12
  have R24_10 : get s24 10 = 0 := (keep24 10).trans R23_10
  have ptr24 : get s24 0 + addr 56 = addr (a.view+56) := by
    rw [show get s24 0 = addr a.view from H24.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read24 := H24.readWord (show Fits (a.view+56) 8 from he.input (by decide : 7 < 8))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H24 (by decide) 9 (by decide) (by decide) (word m a 7) rfl rfl ?_
    [⟨false,addr (a.view+56),8⟩] (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr24,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 56)) s24 = _
    rw [loadField _ _ _ _ _ (by rw [ptr24];exact read24.1),ptr24,read24.2]
    rw [show u64At s24.mem.read8 (a.view+56) = u64At m (a.view+56) from c24.input he (by decide : 7 < 8)] <;> rfl
  intro s25 H25 mem25 R25_9 _ keep25
  have c25 : Filled m a 9 s25.mem.read8 := by rw [mem25];exact c24
  have R25_12 : get s25 12 = offset m a := (keep25 _ (by decide) (by decide)).trans R24_12
  have R25_10 : get s25 10 = 0 := (keep25 _ (by decide) (by decide)).trans R24_10
  have W25 : get s25 9 = addr (value m a 9) := by
    rw [R25_9]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H25 9 1 72 c25 (by decide) (by decide) rfl ?_ W25 _ ?_
  · rw [show get s25 1 = addr a.out from H25.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s26 H26 keep26 c26
  have R26_12 : get s26 12 = offset m a := (keep26 12).trans R25_12
  have R26_10 : get s26 10 = 0 := (keep26 10).trans R25_10
  have W26 : get s26 10 = addr (value m a 10) := by
    rw [R26_10]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H26 10 1 80 c26 (by decide) (by decide) rfl ?_ W26 _ ?_
  · rw [show get s26 1 = addr a.out from H26.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s27 H27 keep27 c27
  have R27_12 : get s27 12 = offset m a := (keep27 12).trans R26_12
  have R27_10 : get s27 10 = 0 := (keep27 10).trans R26_10
  have W27 : get s27 10 = addr (value m a 11) := by
    rw [R27_10]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H27 10 1 88 c27 (by decide) (by decide) rfl ?_ W27 _ ?_
  · rw [show get s27 1 = addr a.out from H27.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s28 H28 keep28 c28
  have R28_12 : get s28 12 = offset m a := (keep28 12).trans R27_12
  have R28_10 : get s28 10 = 0 := (keep28 10).trans R27_10
  have W28 : get s28 10 = addr (value m a 12) := by
    rw [R28_10]
    simp only [value,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,transition] <;> rfl
  refine store ha he H28 10 1 96 c28 (by decide) (by decide) rfl ?_ W28 _ ?_
  · rw [show get s28 1 = addr a.out from H28.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s29 H29 keep29 c29
  have R29_12 : get s29 12 = offset m a := (keep29 12).trans R28_12
  have R29_10 : get s29 10 = 0 := (keep29 10).trans R28_10
  exact done ha 29 0 (by decide) rfl rfl s29 H29.pc H29.running H29.sp H29.fp H29.saved
    H29.loaded ⟨c29.finish he,c29.frame⟩

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def allowedAccesses (a : Args) : List DataAccess :=
  [⟨false,addr (a.view+0),8⟩,
   ⟨false,addr (a.view+8),8⟩,
   ⟨false,addr (a.view+16),8⟩,
   ⟨false,addr (a.view+24),8⟩,
   ⟨true,addr (a.out+0),8⟩,
   ⟨true,addr (a.out+8),8⟩,
   ⟨true,addr (a.out+16),8⟩,
   ⟨true,addr (a.out+24),8⟩,
   ⟨true,addr (a.out+32),8⟩,
   ⟨true,addr (a.out+40),8⟩,
   ⟨false,addr (a.view+32),8⟩,
   ⟨true,addr (a.out+48),8⟩,
   ⟨false,addr (a.view+40),8⟩,
   ⟨true,addr (a.out+56),8⟩,
   ⟨false,addr (a.view+48),8⟩,
   ⟨true,addr (a.out+64),8⟩,
   ⟨false,addr (a.view+56),8⟩,
   ⟨true,addr (a.out+72),8⟩,
   ⟨true,addr (a.out+80),8⟩,
   ⟨true,addr (a.out+88),8⟩,
   ⟨true,addr (a.out+96),8⟩]

private theorem access (e : Env) (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e a)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  have all : (footprint e a).flatMap Event.accesses = allowedAccesses a := rfl
  rw [all] at hx
  clear all h
  unfold allowedAccesses at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx

  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact inside (off := 0) (w := false) he.viewFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 8) (w := false) he.viewFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 16) (w := false) he.viewFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 24) (w := false) he.viewFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 0) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 8) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 16) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 24) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 32) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 40) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 32) (w := false) he.viewFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 48) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 40) (w := false) he.viewFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 56) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 48) (w := false) he.viewFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 64) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 56) (w := false) he.viewFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 72) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 80) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 88) (w := true) he.outFit (by decide) hq
  · rw [← beq_iff_eq.mp hw];exact inside (off := 96) (w := true) he.outFit (by decide) hq

theorem equal : (spec).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution ha he
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => frame q hq,

    fun hn _ _ => (hn postOk.1).elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e (footprint e a) at hc
    unfold footprint at hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    unfold footprint at hev
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hev <;>
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 31

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    simp only [dataBytes, footprint, quiet, rd, wr, pcAt, stack, image, hb, hz, hk, hs]
  refine ⟨hd false,hd true,?_,?_,?_⟩ <;> rfl

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.NodeArchiveQueue.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, quiet, rd, wr, pcAt, hp.1, hp.2.2.2.2.2.1]



private def sampleArgs : Args := ⟨0x2000038, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 124 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 124
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 124 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 124),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 124 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 104 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 124 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 64 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 104 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_archive_queue
