import LanternReference.NodeDbAppend
import LanternModels.ARM64.lantern_node_db_appendImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeDbAppend

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeDbAppend
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 40

abbrev words := lantern_node_db_append.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

def instrs : Array Instr :=
  #[readField 11 0 8,
    regOp .ADD (r 11) (r 0) (r 11),
    readField 10 0 16,
    regOp .ADD (r 11) (r 11) (r 10),
    immOp .ADD 10 10 128,
    publish 10 0 16,
    movZ 9 128,
    publish 9 11 0,
    movZ 9 9,
    publish 9 11 8,
    readField 9 1 0,
    publish 9 11 16,
    readField 9 2 0,
    publish 9 11 24,
    readField 9 3 0,
    publish 9 11 32,
    readField 9 4 0,
    publish 9 11 40,
    readField 9 5 0,
    publish 9 11 48,
    readField 9 5 8,
    publish 9 11 56,
    readField 9 5 16,
    publish 9 11 64,
    readField 9 5 24,
    publish 9 11 72,
    readField 9 5 32,
    publish 9 11 80,
    readField 9 5 40,
    publish 9 11 88,
    readField 9 5 48,
    publish 9 11 96,
    readField 9 5 56,
    publish 9 11 104,
    readField 9 5 64,
    publish 9 11 112,
    readField 9 5 72,
    publish 9 11 120,
    movZ 0 0,
    retInst]

theorem decoded (i : Fin 40) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 160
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 40} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 160 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 160 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 40}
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
  args : ∀ j, j < 6 → get s j = get e.state j
  read : ∀ p, Readable a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  filled : n = 0 ∧ (∀ p, s.mem.read8 p = m p) ∨ Filled m a n s.mem.read8

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    (spec).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {n i : Nat}

private theorem Ready.advance (h : Ready e m a n i s) (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 11)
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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 40)
    (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 11) (v : BitVec 64)
    (nr : isReturn (instrs)[i]! = false) (nc : isCall (instrs)[i]! = false)
    (cpu : e.prog.evalInst (instrs)[i]! s = (put s j v).advancePC)
    (acc : List DataAccess)
    (obs : event (instrs)[i]! s = ⟨pcAt e i,e.state.sp,acc,none⟩)
    (log : List Event) (next : ∀ t, Ready e m a n (i+1) t → t.mem = s.mem → get t j = v →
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
    rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]) same
  exact ⟨f,one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc nr nc cpu obs _ _ walk,rest⟩

private theorem store (ha : admitted e m a) (he : Entry m a) (h : Ready e m a n i s)
    (filled : Filled m a n s.mem.read8) (hn : n < 16) (hi : i < 40) (fetchOp : (instrs)[i]! = publish 9 11 (addr (n*8)))
    (ptr : get s 11 = addr (dst a)) (val : get s 9 = addr (value m a n))
    (log : List Event)
    (next : ∀ t, Ready e m a (n+1) (i+1) t → (∀ j, get t j = get s j) → Filled m a (n+1) t.mem.read8 → Runs e m a t log) :
    Runs e m a s (wr e i (dst a+n*8)::log) := by
  let v := addr (value m a n)
  let post := s.mem.write64 (addr (dst a+n*8)) v
  let t := (s.setMem post).advancePC
  have hf := he.wordFit hn
  have dest : get s 11 + addr (n*8) = addr (dst a+n*8) := by
    rw [ptr,← BitVec.ofNat_add]
  have perm : s.mem.canWrite (get s 11 + addr (n*8)) 8 = true := by
    rw [dest]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (offsetWrite hn
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  have step : Fragment e s t (wr e i (dst a+n*8)) := by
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
      simp [isLazyFree_write64_false s.mem (addr (dst a+n*8)) p v hl]
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp
    · exact Or.inr (filled.next (m'' := post.read8) he hn
        ⟨valueLt m a _,(readLE_write64 s.mem _ v hf).trans (Nat.mod_eq_of_lt (valueLt m a n))⟩
        (read8_write64_outside s.mem _ hf v))
  obtain ⟨f,walk,rest⟩ := next t ht (fun _ => rfl) (ht.filled.resolve_left (by omega))
  exact ⟨f,step _ _ walk,rest⟩

private theorem Ready.arg (h : Ready e m a n i s) (ha : admitted e m a) (j : Nat)
    (hj : j < 6) : get s j = addr ((argsList a)[j]'hj) :=
  (h.args j hj).trans (ha.2.argRegs j hj)

private theorem Ready.readWord (h : Ready e m a n i s) {p : Nat}
    (fit : Fits p 8) (allow : ∀ q, Within p 8 q → Readable a q) :
    s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  refine ⟨canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (allow _ (addr_within_sub fit
    (by decide : 0+8 ≤ 8) hj))),?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 40)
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


def footprint (e : Env) (a : Args) : List Event := [
    rd e 0 (a.list+8) 8,
    quiet e 1,
    rd e 2 (countPtr a) 8,
    quiet e 3,
    quiet e 4,
    wr e 5 (countPtr a),
    quiet e 6,
    wr e 7 (dst a),
    quiet e 8,
    wr e 9 (dst a+8),
    rd e 10 (src a 0) 8,
    wr e 11 (dst a+16),
    rd e 12 (src a 1) 8,
    wr e 13 (dst a+24),
    rd e 14 (src a 2) 8,
    wr e 15 (dst a+32),
    rd e 16 (src a 3) 8,
    wr e 17 (dst a+40),
    rd e 18 (src a 4) 8,
    wr e 19 (dst a+48),
    rd e 20 (src a 5) 8,
    wr e 21 (dst a+56),
    rd e 22 (src a 6) 8,
    wr e 23 (dst a+64),
    rd e 24 (src a 7) 8,
    wr e 25 (dst a+72),
    rd e 26 (src a 8) 8,
    wr e 27 (dst a+80),
    rd e 28 (src a 9) 8,
    wr e 29 (dst a+88),
    rd e 30 (src a 10) 8,
    wr e 31 (dst a+96),
    rd e 32 (src a 11) 8,
    wr e 33 (dst a+104),
    rd e 34 (src a 12) 8,
    wr e 35 (dst a+112),
    rd e 36 (src a 13) 8,
    wr e 37 (dst a+120),
    quiet e 38,
    quiet e 39]

private theorem rows (ha : admitted e m a) (he : Entry m a)
    {s10 : State} (h10 : Ready e m a 2 10 s10) (f10 : Filled m a 2 s10.mem.read8)
    (dst10 : get s10 11 = addr (dst a)) :
    Runs e m a s10 ((footprint e a).drop 10) := by
  have ptr10 : get s10 1 + addr 0 = addr (src a 0) := by
    rw [show get s10 1 = addr a.ident from h10.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  have src10 := he.source (i := 0) (by decide)
  have rd10 := h10.readWord src10.1.fit src10.2
  refine register ha h10 (by decide) 9 (by decide) (by decide) (addr (value m a 2)) rfl rfl ?_
    [⟨false,addr (src a 0),8⟩] (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr10,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 1 (addr 0)) s10 = _
    rw [loadField _ _ _ _ _ (by rw [ptr10];exact rd10.1),ptr10,rd10.2,f10.read he (by decide : 0 < 14)]
    rfl
  intro s11 h11 mem11 val11 keep11
  have dst11 : get s11 11 = addr (dst a) := by rw [keep11 11 (by decide) (by decide),dst10]
  refine store ha he h11 (by rw [mem11];exact f10) (by decide) (by decide) rfl dst11 val11 _ ?_
  intro s12 h12 keep12 f12
  have dst12 : get s12 11 = addr (dst a) := by rw [keep12,dst11]
  have ptr12 : get s12 2 + addr 0 = addr (src a 1) := by
    rw [show get s12 2 = addr a.segment from h12.arg ha 2 (by decide),← BitVec.ofNat_add];rfl
  have src12 := he.source (i := 1) (by decide)
  have rd12 := h12.readWord src12.1.fit src12.2
  refine register ha h12 (by decide) 9 (by decide) (by decide) (addr (value m a 3)) rfl rfl ?_
    [⟨false,addr (src a 1),8⟩] (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr12,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 2 (addr 0)) s12 = _
    rw [loadField _ _ _ _ _ (by rw [ptr12];exact rd12.1),ptr12,rd12.2,f12.read he (by decide : 1 < 14)]
    rfl
  intro s13 h13 mem13 val13 keep13
  have dst13 : get s13 11 = addr (dst a) := by rw [keep13 11 (by decide) (by decide),dst12]
  refine store ha he h13 (by rw [mem13];exact f12) (by decide) (by decide) rfl dst13 val13 _ ?_
  intro s14 h14 keep14 f14
  have dst14 : get s14 11 = addr (dst a) := by rw [keep14,dst13]
  have ptr14 : get s14 3 + addr 0 = addr (src a 2) := by
    rw [show get s14 3 = addr a.sidecars from h14.arg ha 3 (by decide),← BitVec.ofNat_add];rfl
  have src14 := he.source (i := 2) (by decide)
  have rd14 := h14.readWord src14.1.fit src14.2
  refine register ha h14 (by decide) 9 (by decide) (by decide) (addr (value m a 4)) rfl rfl ?_
    [⟨false,addr (src a 2),8⟩] (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr14,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 3 (addr 0)) s14 = _
    rw [loadField _ _ _ _ _ (by rw [ptr14];exact rd14.1),ptr14,rd14.2,f14.read he (by decide : 2 < 14)]
    rfl
  intro s15 h15 mem15 val15 keep15
  have dst15 : get s15 11 = addr (dst a) := by rw [keep15 11 (by decide) (by decide),dst14]
  refine store ha he h15 (by rw [mem15];exact f14) (by decide) (by decide) rfl dst15 val15 _ ?_
  intro s16 h16 keep16 f16
  have dst16 : get s16 11 = addr (dst a) := by rw [keep16,dst15]
  have ptr16 : get s16 4 + addr 0 = addr (src a 3) := by
    rw [show get s16 4 = addr a.offset from h16.arg ha 4 (by decide),← BitVec.ofNat_add];rfl
  have src16 := he.source (i := 3) (by decide)
  have rd16 := h16.readWord src16.1.fit src16.2
  refine register ha h16 (by decide) 9 (by decide) (by decide) (addr (value m a 5)) rfl rfl ?_
    [⟨false,addr (src a 3),8⟩] (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr16,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 4 (addr 0)) s16 = _
    rw [loadField _ _ _ _ _ (by rw [ptr16];exact rd16.1),ptr16,rd16.2,f16.read he (by decide : 3 < 14)]
    rfl
  intro s17 h17 mem17 val17 keep17
  have dst17 : get s17 11 = addr (dst a) := by rw [keep17 11 (by decide) (by decide),dst16]
  refine store ha he h17 (by rw [mem17];exact f16) (by decide) (by decide) rfl dst17 val17 _ ?_
  intro s18 h18 keep18 f18
  have dst18 : get s18 11 = addr (dst a) := by rw [keep18,dst17]
  have ptr18 : get s18 5 + addr 0 = addr (src a 4) := by
    rw [show get s18 5 = addr a.record from h18.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src18 := he.source (i := 4) (by decide)
  have rd18 := h18.readWord src18.1.fit src18.2
  refine register ha h18 (by decide) 9 (by decide) (by decide) (addr (value m a 6)) rfl rfl ?_
    [⟨false,addr (src a 4),8⟩] (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr18,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 0)) s18 = _
    rw [loadField _ _ _ _ _ (by rw [ptr18];exact rd18.1),ptr18,rd18.2,f18.read he (by decide : 4 < 14)]
    rfl
  intro s19 h19 mem19 val19 keep19
  have dst19 : get s19 11 = addr (dst a) := by rw [keep19 11 (by decide) (by decide),dst18]
  refine store ha he h19 (by rw [mem19];exact f18) (by decide) (by decide) rfl dst19 val19 _ ?_
  intro s20 h20 keep20 f20
  have dst20 : get s20 11 = addr (dst a) := by rw [keep20,dst19]
  have ptr20 : get s20 5 + addr 8 = addr (src a 5) := by
    rw [show get s20 5 = addr a.record from h20.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src20 := he.source (i := 5) (by decide)
  have rd20 := h20.readWord src20.1.fit src20.2
  refine register ha h20 (by decide) 9 (by decide) (by decide) (addr (value m a 7)) rfl rfl ?_
    [⟨false,addr (src a 5),8⟩] (Event.mk.injEq .. |>.mpr ⟨h20.pc,h20.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr20,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 8)) s20 = _
    rw [loadField _ _ _ _ _ (by rw [ptr20];exact rd20.1),ptr20,rd20.2,f20.read he (by decide : 5 < 14)]
    rfl
  intro s21 h21 mem21 val21 keep21
  have dst21 : get s21 11 = addr (dst a) := by rw [keep21 11 (by decide) (by decide),dst20]
  refine store ha he h21 (by rw [mem21];exact f20) (by decide) (by decide) rfl dst21 val21 _ ?_
  intro s22 h22 keep22 f22
  have dst22 : get s22 11 = addr (dst a) := by rw [keep22,dst21]
  have ptr22 : get s22 5 + addr 16 = addr (src a 6) := by
    rw [show get s22 5 = addr a.record from h22.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src22 := he.source (i := 6) (by decide)
  have rd22 := h22.readWord src22.1.fit src22.2
  refine register ha h22 (by decide) 9 (by decide) (by decide) (addr (value m a 8)) rfl rfl ?_
    [⟨false,addr (src a 6),8⟩] (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr22,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 16)) s22 = _
    rw [loadField _ _ _ _ _ (by rw [ptr22];exact rd22.1),ptr22,rd22.2,f22.read he (by decide : 6 < 14)]
    rfl
  intro s23 h23 mem23 val23 keep23
  have dst23 : get s23 11 = addr (dst a) := by rw [keep23 11 (by decide) (by decide),dst22]
  refine store ha he h23 (by rw [mem23];exact f22) (by decide) (by decide) rfl dst23 val23 _ ?_
  intro s24 h24 keep24 f24
  have dst24 : get s24 11 = addr (dst a) := by rw [keep24,dst23]
  have ptr24 : get s24 5 + addr 24 = addr (src a 7) := by
    rw [show get s24 5 = addr a.record from h24.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src24 := he.source (i := 7) (by decide)
  have rd24 := h24.readWord src24.1.fit src24.2
  refine register ha h24 (by decide) 9 (by decide) (by decide) (addr (value m a 9)) rfl rfl ?_
    [⟨false,addr (src a 7),8⟩] (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr24,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 24)) s24 = _
    rw [loadField _ _ _ _ _ (by rw [ptr24];exact rd24.1),ptr24,rd24.2,f24.read he (by decide : 7 < 14)]
    rfl
  intro s25 h25 mem25 val25 keep25
  have dst25 : get s25 11 = addr (dst a) := by rw [keep25 11 (by decide) (by decide),dst24]
  refine store ha he h25 (by rw [mem25];exact f24) (by decide) (by decide) rfl dst25 val25 _ ?_
  intro s26 h26 keep26 f26
  have dst26 : get s26 11 = addr (dst a) := by rw [keep26,dst25]
  have ptr26 : get s26 5 + addr 32 = addr (src a 8) := by
    rw [show get s26 5 = addr a.record from h26.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src26 := he.source (i := 8) (by decide)
  have rd26 := h26.readWord src26.1.fit src26.2
  refine register ha h26 (by decide) 9 (by decide) (by decide) (addr (value m a 10)) rfl rfl ?_
    [⟨false,addr (src a 8),8⟩] (Event.mk.injEq .. |>.mpr ⟨h26.pc,h26.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr26,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 32)) s26 = _
    rw [loadField _ _ _ _ _ (by rw [ptr26];exact rd26.1),ptr26,rd26.2,f26.read he (by decide : 8 < 14)]
    rfl
  intro s27 h27 mem27 val27 keep27
  have dst27 : get s27 11 = addr (dst a) := by rw [keep27 11 (by decide) (by decide),dst26]
  refine store ha he h27 (by rw [mem27];exact f26) (by decide) (by decide) rfl dst27 val27 _ ?_
  intro s28 h28 keep28 f28
  have dst28 : get s28 11 = addr (dst a) := by rw [keep28,dst27]
  have ptr28 : get s28 5 + addr 40 = addr (src a 9) := by
    rw [show get s28 5 = addr a.record from h28.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src28 := he.source (i := 9) (by decide)
  have rd28 := h28.readWord src28.1.fit src28.2
  refine register ha h28 (by decide) 9 (by decide) (by decide) (addr (value m a 11)) rfl rfl ?_
    [⟨false,addr (src a 9),8⟩] (Event.mk.injEq .. |>.mpr ⟨h28.pc,h28.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr28,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 40)) s28 = _
    rw [loadField _ _ _ _ _ (by rw [ptr28];exact rd28.1),ptr28,rd28.2,f28.read he (by decide : 9 < 14)]
    rfl
  intro s29 h29 mem29 val29 keep29
  have dst29 : get s29 11 = addr (dst a) := by rw [keep29 11 (by decide) (by decide),dst28]
  refine store ha he h29 (by rw [mem29];exact f28) (by decide) (by decide) rfl dst29 val29 _ ?_
  intro s30 h30 keep30 f30
  have dst30 : get s30 11 = addr (dst a) := by rw [keep30,dst29]
  have ptr30 : get s30 5 + addr 48 = addr (src a 10) := by
    rw [show get s30 5 = addr a.record from h30.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src30 := he.source (i := 10) (by decide)
  have rd30 := h30.readWord src30.1.fit src30.2
  refine register ha h30 (by decide) 9 (by decide) (by decide) (addr (value m a 12)) rfl rfl ?_
    [⟨false,addr (src a 10),8⟩] (Event.mk.injEq .. |>.mpr ⟨h30.pc,h30.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr30,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 48)) s30 = _
    rw [loadField _ _ _ _ _ (by rw [ptr30];exact rd30.1),ptr30,rd30.2,f30.read he (by decide : 10 < 14)]
    rfl
  intro s31 h31 mem31 val31 keep31
  have dst31 : get s31 11 = addr (dst a) := by rw [keep31 11 (by decide) (by decide),dst30]
  refine store ha he h31 (by rw [mem31];exact f30) (by decide) (by decide) rfl dst31 val31 _ ?_
  intro s32 h32 keep32 f32
  have dst32 : get s32 11 = addr (dst a) := by rw [keep32,dst31]
  have ptr32 : get s32 5 + addr 56 = addr (src a 11) := by
    rw [show get s32 5 = addr a.record from h32.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src32 := he.source (i := 11) (by decide)
  have rd32 := h32.readWord src32.1.fit src32.2
  refine register ha h32 (by decide) 9 (by decide) (by decide) (addr (value m a 13)) rfl rfl ?_
    [⟨false,addr (src a 11),8⟩] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr32,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 56)) s32 = _
    rw [loadField _ _ _ _ _ (by rw [ptr32];exact rd32.1),ptr32,rd32.2,f32.read he (by decide : 11 < 14)]
    rfl
  intro s33 h33 mem33 val33 keep33
  have dst33 : get s33 11 = addr (dst a) := by rw [keep33 11 (by decide) (by decide),dst32]
  refine store ha he h33 (by rw [mem33];exact f32) (by decide) (by decide) rfl dst33 val33 _ ?_
  intro s34 h34 keep34 f34
  have dst34 : get s34 11 = addr (dst a) := by rw [keep34,dst33]
  have ptr34 : get s34 5 + addr 64 = addr (src a 12) := by
    rw [show get s34 5 = addr a.record from h34.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src34 := he.source (i := 12) (by decide)
  have rd34 := h34.readWord src34.1.fit src34.2
  refine register ha h34 (by decide) 9 (by decide) (by decide) (addr (value m a 14)) rfl rfl ?_
    [⟨false,addr (src a 12),8⟩] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr34,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 64)) s34 = _
    rw [loadField _ _ _ _ _ (by rw [ptr34];exact rd34.1),ptr34,rd34.2,f34.read he (by decide : 12 < 14)]
    rfl
  intro s35 h35 mem35 val35 keep35
  have dst35 : get s35 11 = addr (dst a) := by rw [keep35 11 (by decide) (by decide),dst34]
  refine store ha he h35 (by rw [mem35];exact f34) (by decide) (by decide) rfl dst35 val35 _ ?_
  intro s36 h36 keep36 f36
  have dst36 : get s36 11 = addr (dst a) := by rw [keep36,dst35]
  have ptr36 : get s36 5 + addr 72 = addr (src a 13) := by
    rw [show get s36 5 = addr a.record from h36.arg ha 5 (by decide),← BitVec.ofNat_add];rfl
  have src36 := he.source (i := 13) (by decide)
  have rd36 := h36.readWord src36.1.fit src36.2
  refine register ha h36 (by decide) 9 (by decide) (by decide) (addr (value m a 15)) rfl rfl ?_
    [⟨false,addr (src a 13),8⟩] (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr36,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 5 (addr 72)) s36 = _
    rw [loadField _ _ _ _ _ (by rw [ptr36];exact rd36.1),ptr36,rd36.2,f36.read he (by decide : 13 < 14)]
    rfl
  intro s37 h37 mem37 val37 keep37
  have dst37 : get s37 11 = addr (dst a) := by rw [keep37 11 (by decide) (by decide),dst36]
  refine store ha he h37 (by rw [mem37];exact f36) (by decide) (by decide) rfl dst37 val37 _ ?_
  intro s38 h38 keep38 f38

  exact done ha 38 0 (by decide) rfl rfl s38 h38.pc h38.running h38.sp h38.fp h38.saved h38.loaded
    ⟨f38.finish he,f38.frame⟩

private theorem header (ha : admitted e m a) (he : Entry m a)
    (h : Ready e m a 0 5 s) (len : get s 10 = addr (a.used+128))
    (pd : get s 11 = addr (dst a)) (eq : s.mem.read8 = m) :
    Runs e m a s ((footprint e a).drop 5) := by
  let v := addr (a.used+128)
  let post := s.mem.write64 (addr (countPtr a)) v
  let t := (s.setMem post).advancePC
  have ptr : get s 0 + 16 = addr (countPtr a) := by
    rw [show get s 0 = addr a.list from h.arg ha 0 (by decide)]
    exact (BitVec.ofNat_add ..).symm
  have perm : s.mem.canWrite (get s 0 + 16) 8 = true := by
    rw [ptr]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (Or.inl
      (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) hj)))
  have step : Fragment e s t (wr e 5 (countPtr a)) := by
    apply one (i := ⟨5,by decide⟩) ha.1 h.loaded h.running h.pc rfl rfl
    · change e.prog.evalInst (publish 10 0 16) s = _
      rw [storeStep _ _ _ _ _ perm,ptr,len]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  have loaded : e.prog.CodeLoaded post :=
    codeAfterStore ha.1 he.countFit v (fun q hq => ha.2.dataApart q (Or.inl hq)) h.loaded

  have f6 : Filled m a 0 t.mem.read8 :=
    initial (m':=s.mem.read8) (congrFun eq)
      ⟨he.usedLt,(readLE_write64 s.mem _ v he.countFit).trans (Nat.mod_eq_of_lt he.usedLt)⟩
      (read8_write64_outside s.mem _ he.countFit v)
  have h6 : Ready e m a 0 6 t := by
    refine ⟨advancePcAt (s := s.setMem post) h.pc,h.running,h.sp,h.fp,h.saved,loaded,h.args,?_,?_,.inr f6⟩
    · intro p hp
      have hr := h.read p hp
      change post.canRead p 1 = true
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hl : s.mem.isLazyFree p = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr (countPtr a)) p v hl]
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp

  suffices run : Runs e m a t ((footprint e a).drop 6) by
    obtain ⟨f,walk,rest⟩ := run
    exact ⟨f,step _ _ walk,rest⟩
  refine register ha h6 (by decide) 9 (by decide) (by decide) (addr 128) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 9 128
  intro s7 h7 mem7 val7 keep7
  have dst7 : get s7 11 = addr (dst a) := by rw [keep7 11 (by decide) (by decide)];exact pd
  refine store ha he h7 (by rw [mem7];exact f6) (by decide) (by decide) rfl dst7 val7 _ ?_
  intro s8 h8 keep8 f8
  refine register ha h8 (by decide) 9 (by decide) (by decide) (addr 9) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 9 9
  intro s9 h9 mem9 val9 keep9
  have dst9 : get s9 11 = addr (dst a) := by rw [keep9 11 (by decide) (by decide),keep8,dst7]
  refine store ha he h9 (by rw [mem9];exact f8) (by decide) (by decide) rfl dst9 val9 _ ?_
  intro s10 h10 keep10 f10
  exact rows ha he h10 f10 (by rw [keep10,dst9])

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2,.inl ⟨rfl,h.memory⟩⟩

  have ptr0 : get s0 0 + addr 8 = addr (a.list+8) := by
    rw [show get s0 0 = addr a.list from H0.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read0 := H0.readWord he.startFit (fun _ hp => Or.inl (by unfold Within at *;omega))
  refine register ha H0 (by decide) 11 (by decide) (by decide) (addr a.start) rfl rfl ?_
    [⟨false,addr (a.list+8),8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 0 (addr 8)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,
      show s0.mem.read8 = m from funext h.memory,he.startEq]
  intro s1 H1 mem1 val1 keep1
  refine register ha H1 (by decide) 11 (by decide) (by decide) (get s1 0 + get s1 11) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) _ ?_
  · exact addRegStep _ _ _ _ _
  intro s2 H2 mem2 val2 keep2
  have ptr2 : get s2 0 + addr 16 = addr (countPtr a) := by
    rw [show get s2 0 = addr a.list from H2.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read2 := H2.readWord he.countFit (fun _ hp => Or.inl (by unfold Within countPtr at *;omega))
  refine register ha H2 (by decide) 10 (by decide) (by decide) (addr a.used) rfl rfl ?_
    [⟨false,addr (countPtr a),8⟩] (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr2,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 16)) s2 = _
    rw [loadField _ _ _ _ _ (by rw [ptr2];exact read2.1),ptr2,read2.2,mem2,mem1,
      show s0.mem.read8 = m from funext h.memory,he.countEq]
  intro s3 H3 mem3 val3 keep3
  refine register ha H3 (by decide) 11 (by decide) (by decide) (get s3 11 + get s3 10) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) _ ?_
  · exact addRegStep _ _ _ _ _
  intro s4 H4 mem4 val4 keep4
  refine register ha H4 (by decide) 10 (by decide) (by decide) (addr (a.used+128)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 10 10 128) s4 = _
    rw [incStep,keep4 10 (by decide) (by decide),val3]
    unfold addr;rw [BitVec.ofNat_add];rfl
  intro s5 H5 mem5 val5 keep5
  refine header ha he H5 val5 ?_ ?_
  · rw [keep5 11 (by decide) (by decide),val4,keep3 11 (by decide) (by decide),val2,val3,val1,
      show get s1 0 = addr a.list from H1.arg ha 0 (by decide),← BitVec.ofNat_add,← BitVec.ofNat_add]
  · rw [mem5,mem4,mem3,mem2,mem1];exact funext h.memory

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)

private def allowedAccesses (a : Args) : List DataAccess := [
    ⟨false,addr (a.list+8),8⟩,
    ⟨false,addr (countPtr a),8⟩,
    ⟨true,addr (countPtr a),8⟩,
    ⟨true,addr (dst a),8⟩,
    ⟨true,addr (dst a+8),8⟩,
    ⟨false,addr (src a 0),8⟩,
    ⟨true,addr (dst a+16),8⟩,
    ⟨false,addr (src a 1),8⟩,
    ⟨true,addr (dst a+24),8⟩,
    ⟨false,addr (src a 2),8⟩,
    ⟨true,addr (dst a+32),8⟩,
    ⟨false,addr (src a 3),8⟩,
    ⟨true,addr (dst a+40),8⟩,
    ⟨false,addr (src a 4),8⟩,
    ⟨true,addr (dst a+48),8⟩,
    ⟨false,addr (src a 5),8⟩,
    ⟨true,addr (dst a+56),8⟩,
    ⟨false,addr (src a 6),8⟩,
    ⟨true,addr (dst a+64),8⟩,
    ⟨false,addr (src a 7),8⟩,
    ⟨true,addr (dst a+72),8⟩,
    ⟨false,addr (src a 8),8⟩,
    ⟨true,addr (dst a+80),8⟩,
    ⟨false,addr (src a 9),8⟩,
    ⟨true,addr (dst a+88),8⟩,
    ⟨false,addr (src a 10),8⟩,
    ⟨true,addr (dst a+96),8⟩,
    ⟨false,addr (src a 11),8⟩,
    ⟨true,addr (dst a+104),8⟩,
    ⟨false,addr (src a 12),8⟩,
    ⟨true,addr (dst a+112),8⟩,
    ⟨false,addr (src a 13),8⟩,
    ⟨true,addr (dst a+120),8⟩]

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
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw]
    have sub := inside (off := 0) (w := false) he.startFit (by decide) hq
    exact Or.inl (by simp only [Within,countPtr] at sub ⊢;omega)
  · rw [← beq_iff_eq.mp hw]
    have sub := inside (off := 0) (w := false) he.countFit (by decide) hq
    exact Or.inl (by simp only [Within,countPtr] at sub ⊢;omega)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inl (inside (off := 0) (w := true) he.countFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 0) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 8) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 0 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 0 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 16) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 1 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 1 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 24) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 2 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 2 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 32) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 3 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 3 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 40) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 4 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 4 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 48) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 5 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 5 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 56) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 6 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 6 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 64) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 7 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 7 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 72) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 8 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 8 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 80) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 9 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 9 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 88) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 10 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 10 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 96) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 11 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 11 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 104) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 12 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 12 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 112) (w := true) he.outFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact (he.source (by decide : 13 < 14)).2 _ (inside (off := 0) (w := false) (he.source (by decide : 13 < 14)).1.fit (by decide) hq)
  · rw [← beq_iff_eq.mp hw]
    exact Or.inr (inside (off := 120) (w := true) he.outFit (by decide) hq)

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
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 40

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

abbrev ControlTrace := Lantern.Reference.NodeDbAppend.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, quiet, rd, wr, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨0x2000000,0x2100000,0x2100008,0x2100010,0x2100018,0x2200000,152,24,0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  if _q = 0x2000000 then 152 else if _q = 0x2000008 then 24 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 160 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((((((RegFile.empty).write 0 (addr sampleArgs.list)).write 1 (addr sampleArgs.ident)).write 2 (addr sampleArgs.segment)).write 3 (addr sampleArgs.sidecars)).write 4 (addr sampleArgs.offset)).write 5 (addr sampleArgs.record)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 160
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  have hi100 : i < 160 := by exact hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 160),
      getElem!_pos (sampleProg).code i hi]
    rfl
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl,rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 160 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 160 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 160))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, (spec).entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals try apply Input.mk
    all_goals first | (unfold Fits;decide) | (unfold Apart;decide) | (decide +kernel)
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
      | 0 | 1 | 2 | 3 | 4 | 5 => rfl
      | _ + 6 => change _ < 6 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      unfold Writable countPtr dst Within sampleArgs at hq
      dsimp only at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 160 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Readable sampleArgs q at hq
      unfold Readable Within sampleArgs at hq
      dsimp only at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      unfold Writable countPtr dst Within sampleArgs at hq
      dsimp only at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.NodeDbAppend
