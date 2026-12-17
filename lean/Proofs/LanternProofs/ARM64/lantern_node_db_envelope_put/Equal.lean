import LanternReference.NodeDbEnvelopePut
import LanternModels.ARM64.lantern_node_db_envelope_putImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_db_envelope_put

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeDbEnvelopePut
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 30

abbrev words := lantern_node_db_envelope_put.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

private abbrev eor (a b : Nat) : Instr := .logicalShift .W64 .EOR (r a) (r a) (r b) .LSL 0
private abbrev combine : Instr := .logicalShift .W64 .ORR (r 9) (r 9) (r 10) .LSL 0
private abbrev check : Instr := .addSubImm .W64 .SUBS .xzr (r 9) 0 false
private abbrev chooseKind : Instr := .condSelect .W64 .CSEL (r 12) (r 12) .xzr .EQ

def instrs : Array Instr :=
  #[readField 9 0 224, movZ 12 6, eor 9 12, readField 10 0 176,
    readField 11 1 144, eor 10 11, combine, readField 10 0 184,
    readField 11 1 152, eor 10 11, combine, readField 10 0 192,
    readField 11 1 160, eor 10 11, combine, readField 10 0 200,
    readField 11 1 168, eor 10 11, combine, check,
    chooseKind, readField 9 0 216, readField 10 0 232, readField 11 0 64,
    publish 12 2 0, publish 9 2 8, publish 10 2 16, publish 11 2 24,
    movZ 0 0, retInst]
theorem decoded (i : Fin 30) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 120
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 30} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 120 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 120 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 30}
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
  args : ∀ j, j < 3 → get s j = get e.state j
  read : ∀ p, Readable a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  filled : n = 0 ∧ (∀ p, s.mem.read8 p = m p) ∨ Filled m a n s.mem.read8

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    (spec).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {n i : Nat}

private theorem Ready.advance (h : Ready e m a n i s) (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 12)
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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 30)
    (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 12) (v : BitVec 64)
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
    (src base : Nat) (d : Nat) (filled : Filled m a n s.mem.read8) (hn : n < 4) (hi : i < 30) (fetchOp : (instrs)[i]! = publish src base (addr d))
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
    (hj : j < 3) : get s j = addr ((argsList a)[j]'hj) :=
  (h.args j hj).trans (ha.2.argRegs j hj)

private theorem Ready.readWord (h : Ready e m a n i s) {p : Nat}
    (fit : Fits p 8) (allow : ∀ q, Within p 8 q → Readable a q) :
    s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  refine ⟨canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (allow _ (addr_within_sub fit
    (by decide : 0+8 ≤ 8) hj))),?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 30)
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


private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl



private theorem Ready.flags (h : Ready e m a n i s) (p : PState) :
    Ready e m a n (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.args,h.read,h.write,h.filled⟩

private theorem silent (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 30)
    {t : State} (op : Instr) (dec : (instrs)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (obs : event op s = quiet e i) : Fragment e s t (quiet e i) := by
  apply one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [dec];assumption




private theorem xorStep (p : Program) (st : State) (x y : Nat) :
    p.evalInst (eor x y) st = (put st x (get st x ^^^ get st y)).advancePC := by
  simp [Program.evalInst,eor,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
  <;> rfl

private theorem orStep (p : Program) (st : State) :
    p.evalInst combine st = (put st 9 (get st 9 ||| get st 10)).advancePC := by
  simp [Program.evalInst,combine,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
  <;> rfl

private theorem kindStep (p : Program) (s : State) :
    p.evalInst chooseKind s = (put s 12 (if ConditionHolds .EQ s.pstate then get s 12 else 0)).advancePC := by
  by_cases h : ConditionHolds .EQ s.pstate = true <;>
    simp [Program.evalInst,execInstWithSvc,chooseKind,execCondSelect,State.writeReg,State.readReg,h] <;> rfl

def footprint (e : Env) (a : Args) : List Event :=
  [rd e 0 (a.view+224) 8,quiet e 1,quiet e 2,rd e 3 (a.view+176) 8,
   rd e 4 (a.child+144) 8,quiet e 5,quiet e 6,rd e 7 (a.view+184) 8,
   rd e 8 (a.child+152) 8,quiet e 9,quiet e 10,rd e 11 (a.view+192) 8,
   rd e 12 (a.child+160) 8,quiet e 13,quiet e 14,rd e 15 (a.view+200) 8,
   rd e 16 (a.child+168) 8,quiet e 17,quiet e 18,quiet e 19,
   quiet e 20,rd e 21 (a.view+216) 8,rd e 22 (a.view+232) 8,rd e 23 (a.view+64) 8,
   wr e 24 (a.out+0),wr e 25 (a.out+8),wr e 26 (a.out+16),wr e 27 (a.out+24),
   quiet e 28,quiet e 29]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2,.inl ⟨rfl,h.memory⟩⟩



  have M0 : s0.mem.read8 = m := funext h.memory

  have ptr0 : get s0 0 + addr 224 = addr (a.view+224) := by
    rw [show get s0 0 = addr a.view from H0.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read0 := H0.readWord (fieldFit he.viewFit (by decide : 224+8 ≤ 248))
    (fun _ hp => Or.inl (fieldRead (by decide : 224+8 ≤ 248) hp))
  refine register ha H0 (by decide) 9 (by decide) (by decide) (word m (a.view+224)) rfl rfl ?_
    [⟨false,addr (a.view+224),8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 224)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,M0];rfl
  intro s1 H1 mem1 R1_9 _ keep1
  have M1 : s1.mem.read8 = m := by rw [mem1];exact M0
  refine register ha H1 (by decide) 12 (by decide) (by decide) (6) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 12 6
  intro s2 H2 mem2 R2_12 _ keep2
  have M2 : s2.mem.read8 = m := by rw [mem2];exact M1
  have R2_9 : get s2 9 = word m (a.view+224) := (keep2 _ (by decide) (by decide)).trans R1_9
  let d2 : W := word m (a.view+224) ^^^ 6
  refine register ha H2 (by decide) 9 (by decide) (by decide) (d2) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (eor 9 12) s2 = _
    rw [xorStep,R2_9,R2_12]
  intro s3 H3 mem3 R3_9 _ keep3
  have M3 : s3.mem.read8 = m := by rw [mem3];exact M2
  have R3_12 : get s3 12 = 6 := (keep3 _ (by decide) (by decide)).trans R2_12
  have ptr3 : get s3 0 + addr 176 = addr (a.view+176) := by
    rw [show get s3 0 = addr a.view from H3.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read3 := H3.readWord (fieldFit he.viewFit (by decide : 176+8 ≤ 248))
    (fun _ hp => Or.inl (fieldRead (by decide : 176+8 ≤ 248) hp))
  refine register ha H3 (by decide) 10 (by decide) (by decide) (word m (a.view+176)) rfl rfl ?_
    [⟨false,addr (a.view+176),8⟩] (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr3,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 176)) s3 = _
    rw [loadField _ _ _ _ _ (by rw [ptr3];exact read3.1),ptr3,read3.2,M3];rfl
  intro s4 H4 mem4 R4_10 _ keep4
  have M4 : s4.mem.read8 = m := by rw [mem4];exact M3
  have R4_9 : get s4 9 = d2 := (keep4 _ (by decide) (by decide)).trans R3_9
  have R4_12 : get s4 12 = 6 := (keep4 _ (by decide) (by decide)).trans R3_12
  have ptr4 : get s4 1 + addr 144 = addr (a.child+144) := by
    rw [show get s4 1 = addr a.child from H4.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read4 := H4.readWord (fieldFit he.childFit (by decide : 144+8 ≤ 248))
    (fun _ hp => Or.inr (fieldRead (by decide : 144+8 ≤ 248) hp))
  refine register ha H4 (by decide) 11 (by decide) (by decide) (word m (a.child+144)) rfl rfl ?_
    [⟨false,addr (a.child+144),8⟩] (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr4,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 1 (addr 144)) s4 = _
    rw [loadField _ _ _ _ _ (by rw [ptr4];exact read4.1),ptr4,read4.2,M4];rfl
  intro s5 H5 mem5 R5_11 _ keep5
  have M5 : s5.mem.read8 = m := by rw [mem5];exact M4
  have R5_9 : get s5 9 = d2 := (keep5 _ (by decide) (by decide)).trans R4_9
  have R5_12 : get s5 12 = 6 := (keep5 _ (by decide) (by decide)).trans R4_12
  have R5_10 : get s5 10 = word m (a.view+176) := (keep5 _ (by decide) (by decide)).trans R4_10
  let d5 : W := word m (a.view+176) ^^^ word m (a.child+144)
  refine register ha H5 (by decide) 10 (by decide) (by decide) (d5) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (eor 10 11) s5 = _
    rw [xorStep,R5_10,R5_11]
  intro s6 H6 mem6 R6_10 _ keep6
  have M6 : s6.mem.read8 = m := by rw [mem6];exact M5
  have R6_9 : get s6 9 = d2 := (keep6 _ (by decide) (by decide)).trans R5_9
  have R6_12 : get s6 12 = 6 := (keep6 _ (by decide) (by decide)).trans R5_12
  let d6 : W := d2 ||| d5
  refine register ha H6 (by decide) 9 (by decide) (by decide) (d6) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (combine) s6 = _
    rw [orStep,R6_9,R6_10]
  intro s7 H7 mem7 R7_9 _ keep7
  have M7 : s7.mem.read8 = m := by rw [mem7];exact M6
  have R7_12 : get s7 12 = 6 := (keep7 _ (by decide) (by decide)).trans R6_12
  have ptr7 : get s7 0 + addr 184 = addr (a.view+184) := by
    rw [show get s7 0 = addr a.view from H7.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read7 := H7.readWord (fieldFit he.viewFit (by decide : 184+8 ≤ 248))
    (fun _ hp => Or.inl (fieldRead (by decide : 184+8 ≤ 248) hp))
  refine register ha H7 (by decide) 10 (by decide) (by decide) (word m (a.view+184)) rfl rfl ?_
    [⟨false,addr (a.view+184),8⟩] (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr7,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 184)) s7 = _
    rw [loadField _ _ _ _ _ (by rw [ptr7];exact read7.1),ptr7,read7.2,M7];rfl
  intro s8 H8 mem8 R8_10 _ keep8
  have M8 : s8.mem.read8 = m := by rw [mem8];exact M7
  have R8_9 : get s8 9 = d6 := (keep8 _ (by decide) (by decide)).trans R7_9
  have R8_12 : get s8 12 = 6 := (keep8 _ (by decide) (by decide)).trans R7_12
  have ptr8 : get s8 1 + addr 152 = addr (a.child+152) := by
    rw [show get s8 1 = addr a.child from H8.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read8 := H8.readWord (fieldFit he.childFit (by decide : 152+8 ≤ 248))
    (fun _ hp => Or.inr (fieldRead (by decide : 152+8 ≤ 248) hp))
  refine register ha H8 (by decide) 11 (by decide) (by decide) (word m (a.child+152)) rfl rfl ?_
    [⟨false,addr (a.child+152),8⟩] (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr8,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 1 (addr 152)) s8 = _
    rw [loadField _ _ _ _ _ (by rw [ptr8];exact read8.1),ptr8,read8.2,M8];rfl
  intro s9 H9 mem9 R9_11 _ keep9
  have M9 : s9.mem.read8 = m := by rw [mem9];exact M8
  have R9_9 : get s9 9 = d6 := (keep9 _ (by decide) (by decide)).trans R8_9
  have R9_12 : get s9 12 = 6 := (keep9 _ (by decide) (by decide)).trans R8_12
  have R9_10 : get s9 10 = word m (a.view+184) := (keep9 _ (by decide) (by decide)).trans R8_10
  let d9 : W := word m (a.view+184) ^^^ word m (a.child+152)
  refine register ha H9 (by decide) 10 (by decide) (by decide) (d9) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (eor 10 11) s9 = _
    rw [xorStep,R9_10,R9_11]
  intro s10 H10 mem10 R10_10 _ keep10
  have M10 : s10.mem.read8 = m := by rw [mem10];exact M9
  have R10_9 : get s10 9 = d6 := (keep10 _ (by decide) (by decide)).trans R9_9
  have R10_12 : get s10 12 = 6 := (keep10 _ (by decide) (by decide)).trans R9_12
  let d10 : W := d6 ||| d9
  refine register ha H10 (by decide) 9 (by decide) (by decide) (d10) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (combine) s10 = _
    rw [orStep,R10_9,R10_10]
  intro s11 H11 mem11 R11_9 _ keep11
  have M11 : s11.mem.read8 = m := by rw [mem11];exact M10
  have R11_12 : get s11 12 = 6 := (keep11 _ (by decide) (by decide)).trans R10_12
  have ptr11 : get s11 0 + addr 192 = addr (a.view+192) := by
    rw [show get s11 0 = addr a.view from H11.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read11 := H11.readWord (fieldFit he.viewFit (by decide : 192+8 ≤ 248))
    (fun _ hp => Or.inl (fieldRead (by decide : 192+8 ≤ 248) hp))
  refine register ha H11 (by decide) 10 (by decide) (by decide) (word m (a.view+192)) rfl rfl ?_
    [⟨false,addr (a.view+192),8⟩] (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr11,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 192)) s11 = _
    rw [loadField _ _ _ _ _ (by rw [ptr11];exact read11.1),ptr11,read11.2,M11];rfl
  intro s12 H12 mem12 R12_10 _ keep12
  have M12 : s12.mem.read8 = m := by rw [mem12];exact M11
  have R12_9 : get s12 9 = d10 := (keep12 _ (by decide) (by decide)).trans R11_9
  have R12_12 : get s12 12 = 6 := (keep12 _ (by decide) (by decide)).trans R11_12
  have ptr12 : get s12 1 + addr 160 = addr (a.child+160) := by
    rw [show get s12 1 = addr a.child from H12.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read12 := H12.readWord (fieldFit he.childFit (by decide : 160+8 ≤ 248))
    (fun _ hp => Or.inr (fieldRead (by decide : 160+8 ≤ 248) hp))
  refine register ha H12 (by decide) 11 (by decide) (by decide) (word m (a.child+160)) rfl rfl ?_
    [⟨false,addr (a.child+160),8⟩] (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr12,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 1 (addr 160)) s12 = _
    rw [loadField _ _ _ _ _ (by rw [ptr12];exact read12.1),ptr12,read12.2,M12];rfl
  intro s13 H13 mem13 R13_11 _ keep13
  have M13 : s13.mem.read8 = m := by rw [mem13];exact M12
  have R13_9 : get s13 9 = d10 := (keep13 _ (by decide) (by decide)).trans R12_9
  have R13_12 : get s13 12 = 6 := (keep13 _ (by decide) (by decide)).trans R12_12
  have R13_10 : get s13 10 = word m (a.view+192) := (keep13 _ (by decide) (by decide)).trans R12_10
  let d13 : W := word m (a.view+192) ^^^ word m (a.child+160)
  refine register ha H13 (by decide) 10 (by decide) (by decide) (d13) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (eor 10 11) s13 = _
    rw [xorStep,R13_10,R13_11]
  intro s14 H14 mem14 R14_10 _ keep14
  have M14 : s14.mem.read8 = m := by rw [mem14];exact M13
  have R14_9 : get s14 9 = d10 := (keep14 _ (by decide) (by decide)).trans R13_9
  have R14_12 : get s14 12 = 6 := (keep14 _ (by decide) (by decide)).trans R13_12
  let d14 : W := d10 ||| d13
  refine register ha H14 (by decide) 9 (by decide) (by decide) (d14) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (combine) s14 = _
    rw [orStep,R14_9,R14_10]
  intro s15 H15 mem15 R15_9 _ keep15
  have M15 : s15.mem.read8 = m := by rw [mem15];exact M14
  have R15_12 : get s15 12 = 6 := (keep15 _ (by decide) (by decide)).trans R14_12
  have ptr15 : get s15 0 + addr 200 = addr (a.view+200) := by
    rw [show get s15 0 = addr a.view from H15.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read15 := H15.readWord (fieldFit he.viewFit (by decide : 200+8 ≤ 248))
    (fun _ hp => Or.inl (fieldRead (by decide : 200+8 ≤ 248) hp))
  refine register ha H15 (by decide) 10 (by decide) (by decide) (word m (a.view+200)) rfl rfl ?_
    [⟨false,addr (a.view+200),8⟩] (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr15,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 200)) s15 = _
    rw [loadField _ _ _ _ _ (by rw [ptr15];exact read15.1),ptr15,read15.2,M15];rfl
  intro s16 H16 mem16 R16_10 _ keep16
  have M16 : s16.mem.read8 = m := by rw [mem16];exact M15
  have R16_9 : get s16 9 = d14 := (keep16 _ (by decide) (by decide)).trans R15_9
  have R16_12 : get s16 12 = 6 := (keep16 _ (by decide) (by decide)).trans R15_12
  have ptr16 : get s16 1 + addr 168 = addr (a.child+168) := by
    rw [show get s16 1 = addr a.child from H16.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read16 := H16.readWord (fieldFit he.childFit (by decide : 168+8 ≤ 248))
    (fun _ hp => Or.inr (fieldRead (by decide : 168+8 ≤ 248) hp))
  refine register ha H16 (by decide) 11 (by decide) (by decide) (word m (a.child+168)) rfl rfl ?_
    [⟨false,addr (a.child+168),8⟩] (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr16,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 1 (addr 168)) s16 = _
    rw [loadField _ _ _ _ _ (by rw [ptr16];exact read16.1),ptr16,read16.2,M16];rfl
  intro s17 H17 mem17 R17_11 _ keep17
  have M17 : s17.mem.read8 = m := by rw [mem17];exact M16
  have R17_9 : get s17 9 = d14 := (keep17 _ (by decide) (by decide)).trans R16_9
  have R17_12 : get s17 12 = 6 := (keep17 _ (by decide) (by decide)).trans R16_12
  have R17_10 : get s17 10 = word m (a.view+200) := (keep17 _ (by decide) (by decide)).trans R16_10
  let d17 : W := word m (a.view+200) ^^^ word m (a.child+168)
  refine register ha H17 (by decide) 10 (by decide) (by decide) (d17) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (eor 10 11) s17 = _
    rw [xorStep,R17_10,R17_11]
  intro s18 H18 mem18 R18_10 _ keep18
  have M18 : s18.mem.read8 = m := by rw [mem18];exact M17
  have R18_9 : get s18 9 = d14 := (keep18 _ (by decide) (by decide)).trans R17_9
  have R18_12 : get s18 12 = 6 := (keep18 _ (by decide) (by decide)).trans R17_12
  let d18 : W := d14 ||| d17
  refine register ha H18 (by decide) 9 (by decide) (by decide) (d18) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (combine) s18 = _
    rw [orStep,R18_9,R18_10]
  intro s19 H19 mem19 R19_9 _ keep19
  have M19 : s19.mem.read8 = m := by rw [mem19];exact M18
  have R19_12 : get s19 12 = 6 := (keep19 _ (by decide) (by decide)).trans R18_12
  let s20 := (s19.setPState (AddWithCarry64 (mismatch m a) (~~~0) true).2).advancePC
  have H20 : Ready e m a 0 20 s20 := H19.flags _
  have S19 : e.prog.evalInst check s19 = s20 := by
    change (s19.setPState (AddWithCarry64 (get s19 9) (~~~0) true).2).advancePC = _
    rw [R19_9];rfl
  refine thenRun (silent ha H19 (by decide) _ rfl rfl rfl S19
    (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)) ?_
  have M20 : s20.mem.read8 = m := M19
  have C20 : ConditionHolds .EQ s20.pstate = decide (mismatch m a = 0) := condEQ _ _
  have R20_12 : get s20 12 = 6 := R19_12
  refine register ha H20 (by decide) 12 (by decide) (by decide) (output m a 0) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst chooseKind s20 = _
    rw [kindStep,C20,R20_12]
    simp only [decide_eq_true_eq] <;> rfl
  intro s21 H21 mem21 R21_12 _ keep21
  have M21 : s21.mem.read8 = m := by rw [mem21];exact M20
  have ptr21 : get s21 0 + addr 216 = addr (a.view+216) := by
    rw [show get s21 0 = addr a.view from H21.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read21 := H21.readWord (fieldFit he.viewFit (by decide : 216+8 ≤ 248))
    (fun _ hp => Or.inl (fieldRead (by decide : 216+8 ≤ 248) hp))
  refine register ha H21 (by decide) 9 (by decide) (by decide) (word m (a.view+216)) rfl rfl ?_
    [⟨false,addr (a.view+216),8⟩] (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr21,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 216)) s21 = _
    rw [loadField _ _ _ _ _ (by rw [ptr21];exact read21.1),ptr21,read21.2,M21];rfl
  intro s22 H22 mem22 R22_9 _ keep22
  have M22 : s22.mem.read8 = m := by rw [mem22];exact M21
  have R22_12 : get s22 12 = output m a 0 := (keep22 _ (by decide) (by decide)).trans R21_12
  have ptr22 : get s22 0 + addr 232 = addr (a.view+232) := by
    rw [show get s22 0 = addr a.view from H22.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read22 := H22.readWord (fieldFit he.viewFit (by decide : 232+8 ≤ 248))
    (fun _ hp => Or.inl (fieldRead (by decide : 232+8 ≤ 248) hp))
  refine register ha H22 (by decide) 10 (by decide) (by decide) (word m (a.view+232)) rfl rfl ?_
    [⟨false,addr (a.view+232),8⟩] (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr22,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 232)) s22 = _
    rw [loadField _ _ _ _ _ (by rw [ptr22];exact read22.1),ptr22,read22.2,M22];rfl
  intro s23 H23 mem23 R23_10 _ keep23
  have M23 : s23.mem.read8 = m := by rw [mem23];exact M22
  have R23_12 : get s23 12 = output m a 0 := (keep23 _ (by decide) (by decide)).trans R22_12
  have R23_9 : get s23 9 = word m (a.view+216) := (keep23 _ (by decide) (by decide)).trans R22_9
  have ptr23 : get s23 0 + addr 64 = addr (a.view+64) := by
    rw [show get s23 0 = addr a.view from H23.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read23 := H23.readWord (fieldFit he.viewFit (by decide : 64+8 ≤ 248))
    (fun _ hp => Or.inl (fieldRead (by decide : 64+8 ≤ 248) hp))
  refine register ha H23 (by decide) 11 (by decide) (by decide) (word m (a.view+64)) rfl rfl ?_
    [⟨false,addr (a.view+64),8⟩] (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr23,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 0 (addr 64)) s23 = _
    rw [loadField _ _ _ _ _ (by rw [ptr23];exact read23.1),ptr23,read23.2,M23];rfl
  intro s24 H24 mem24 R24_11 _ keep24
  have M24 : s24.mem.read8 = m := by rw [mem24];exact M23
  have R24_12 : get s24 12 = output m a 0 := (keep24 _ (by decide) (by decide)).trans R23_12
  have R24_9 : get s24 9 = word m (a.view+216) := (keep24 _ (by decide) (by decide)).trans R23_9
  have R24_10 : get s24 10 = word m (a.view+232) := (keep24 _ (by decide) (by decide)).trans R23_10
  have c24 : Filled m a 0 s24.mem.read8 := by rw [M24];exact empty ..
  have value24 : get s24 12 = addr (value m a 0) := by
    rw [show get s24 12 = output m a 0 from R24_12,value]
    exact (show output m a 0 = addr (output m a 0).toNat by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output m a 0).isLt])
  refine store ha he H24 12 2 0 c24 (by decide) (by decide) rfl ?_ value24 _ ?_
  · rw [show get s24 2 = addr a.out from H24.arg ha 2 (by decide),← BitVec.ofNat_add] <;> rfl
  intro s25 H25 keep25 c25
  have value25 : get s25 9 = addr (value m a 1) := by
    rw [show get s25 9 = word m (a.view+216) from ((keep25 9).trans R24_9),value]
    exact (show output m a 1 = addr (output m a 1).toNat by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output m a 1).isLt])
  refine store ha he H25 9 2 8 c25 (by decide) (by decide) rfl ?_ value25 _ ?_
  · rw [show get s25 2 = addr a.out from H25.arg ha 2 (by decide),← BitVec.ofNat_add] <;> rfl
  intro s26 H26 keep26 c26
  have value26 : get s26 10 = addr (value m a 2) := by
    rw [show get s26 10 = word m (a.view+232) from ((keep26 10).trans ((keep25 10).trans R24_10)),value]
    exact (show output m a 2 = addr (output m a 2).toNat by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output m a 2).isLt])
  refine store ha he H26 10 2 16 c26 (by decide) (by decide) rfl ?_ value26 _ ?_
  · rw [show get s26 2 = addr a.out from H26.arg ha 2 (by decide),← BitVec.ofNat_add] <;> rfl
  intro s27 H27 keep27 c27
  have value27 : get s27 11 = addr (value m a 3) := by
    rw [show get s27 11 = word m (a.view+64) from ((keep27 11).trans ((keep26 11).trans ((keep25 11).trans R24_11))),value]
    exact (show output m a 3 = addr (output m a 3).toNat by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (output m a 3).isLt])
  refine store ha he H27 11 2 24 c27 (by decide) (by decide) rfl ?_ value27 _ ?_
  · rw [show get s27 2 = addr a.out from H27.arg ha 2 (by decide),← BitVec.ofNat_add] <;> rfl
  intro s28 H28 keep28 c28
  exact done ha 28 0 (by decide) rfl rfl s28 H28.pc H28.running H28.sp H28.fp H28.saved
    H28.loaded ⟨c28.finish he,c28.frame⟩

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def allowedAccesses (a : Args) : List DataAccess :=
  [⟨false,addr (a.view+224),8⟩,
   ⟨false,addr (a.view+176),8⟩,
   ⟨false,addr (a.child+144),8⟩,
   ⟨false,addr (a.view+184),8⟩,
   ⟨false,addr (a.child+152),8⟩,
   ⟨false,addr (a.view+192),8⟩,
   ⟨false,addr (a.child+160),8⟩,
   ⟨false,addr (a.view+200),8⟩,
   ⟨false,addr (a.child+168),8⟩,
   ⟨false,addr (a.view+216),8⟩,
   ⟨false,addr (a.view+232),8⟩,
   ⟨false,addr (a.view+64),8⟩,
   ⟨true,addr (a.out+0),8⟩,
   ⟨true,addr (a.out+8),8⟩,
   ⟨true,addr (a.out+16),8⟩,
   ⟨true,addr (a.out+24),8⟩]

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

  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 224) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 176) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 144) (w := false) (he.childFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 184) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 152) (w := false) (he.childFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 192) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 160) (w := false) (he.childFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 200) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 168) (w := false) (he.childFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 216) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 232) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 64) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 0) (w := true) (he.outFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 8) (w := true) (he.outFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 16) (w := true) (he.outFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 24) (w := true) (he.outFit) (by decide) hq)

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
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 30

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

abbrev ControlTrace := Lantern.Reference.NodeDbEnvelopePut.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, quiet, rd, wr, pcAt, hp.1, hp.2.2.2.2.2.1]



private def sampleArgs : Args := ⟨0x2000038, 0x2010000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 120 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.view)).write 1 (addr sampleArgs.child)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 120
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 120 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 120),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 120 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 120 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 120))]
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
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 32) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 120 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 248) ∨ (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 248) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 32) at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_db_envelope_put
