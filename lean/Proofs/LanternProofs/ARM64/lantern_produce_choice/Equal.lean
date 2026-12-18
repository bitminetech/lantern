import LanternProofs.ProduceChoiceWords
import LanternReference.ProduceChoice
import LanternModels.ARM64.lantern_produce_choiceImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_produce_choice

open Lantern.Proofs.ProduceChoice
open Lantern.Proofs.ARM64.lantern_seen_size (lsl lsr lslStep lsrStep)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceChoice
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subsRegStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 100

abbrev words := lantern_produce_choice.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

def instrs : Array Instr :=
  #[movZ 13 0,
    movZ 14 100,
    readField 10 0 24,
    lsr 9 10 32,
    lsl 13 13 32,
    regOp .ADD (r 9) (r 9) (r 13),
    .dataProc2 .W64 .UDIV (r 11) (r 9) (r 14),
    .dataProc3 .W64 .MADD (r 13) (r 11) (r 14) .xzr,
    regOp .SUB (r 13) (r 9) (r 13),
    lsl 9 10 32,
    lsr 9 9 32,
    lsl 13 13 32,
    regOp .ADD (r 9) (r 9) (r 13),
    .dataProc2 .W64 .UDIV (r 12) (r 9) (r 14),
    .dataProc3 .W64 .MADD (r 13) (r 12) (r 14) .xzr,
    regOp .SUB (r 13) (r 9) (r 13),
    lsl 11 11 32,
    regOp .ADD (r 5) (r 12) (r 11),
    readField 10 0 16,
    lsr 9 10 32,
    lsl 13 13 32,
    regOp .ADD (r 9) (r 9) (r 13),
    .dataProc2 .W64 .UDIV (r 11) (r 9) (r 14),
    .dataProc3 .W64 .MADD (r 13) (r 11) (r 14) .xzr,
    regOp .SUB (r 13) (r 9) (r 13),
    lsl 9 10 32,
    lsr 9 9 32,
    lsl 13 13 32,
    regOp .ADD (r 9) (r 9) (r 13),
    .dataProc2 .W64 .UDIV (r 12) (r 9) (r 14),
    .dataProc3 .W64 .MADD (r 13) (r 12) (r 14) .xzr,
    regOp .SUB (r 13) (r 9) (r 13),
    lsl 11 11 32,
    regOp .ADD (r 4) (r 12) (r 11),
    readField 10 0 8,
    lsr 9 10 32,
    lsl 13 13 32,
    regOp .ADD (r 9) (r 9) (r 13),
    .dataProc2 .W64 .UDIV (r 11) (r 9) (r 14),
    .dataProc3 .W64 .MADD (r 13) (r 11) (r 14) .xzr,
    regOp .SUB (r 13) (r 9) (r 13),
    lsl 9 10 32,
    lsr 9 9 32,
    lsl 13 13 32,
    regOp .ADD (r 9) (r 9) (r 13),
    .dataProc2 .W64 .UDIV (r 12) (r 9) (r 14),
    .dataProc3 .W64 .MADD (r 13) (r 12) (r 14) .xzr,
    regOp .SUB (r 13) (r 9) (r 13),
    lsl 11 11 32,
    regOp .ADD (r 3) (r 12) (r 11),
    readField 10 0 0,
    lsr 9 10 32,
    lsl 13 13 32,
    regOp .ADD (r 9) (r 9) (r 13),
    .dataProc2 .W64 .UDIV (r 11) (r 9) (r 14),
    .dataProc3 .W64 .MADD (r 13) (r 11) (r 14) .xzr,
    regOp .SUB (r 13) (r 9) (r 13),
    lsl 9 10 32,
    lsr 9 9 32,
    lsl 13 13 32,
    regOp .ADD (r 9) (r 9) (r 13),
    .dataProc2 .W64 .UDIV (r 12) (r 9) (r 14),
    .dataProc3 .W64 .MADD (r 13) (r 12) (r 14) .xzr,
    regOp .SUB (r 13) (r 9) (r 13),
    lsl 11 11 32,
    regOp .ADD (r 2) (r 12) (r 11),
    readField 15 0 64,
    .dataProc3 .W64 .MADD (r 6) (r 2) (r 15) .xzr,
    .dataProc3 .W64 .UMULH (r 10) (r 2) (r 15) .xzr,
    .dataProc3 .W64 .MADD (r 7) (r 3) (r 15) .xzr,
    .dataProc3 .W64 .UMULH (r 11) (r 3) (r 15) .xzr,
    regOp .ADDS (r 7) (r 7) (r 10),
    .addSubCarry .W64 .ADD (r 10) (r 11) .xzr,
    .dataProc3 .W64 .MADD (r 8) (r 4) (r 15) .xzr,
    .dataProc3 .W64 .UMULH (r 11) (r 4) (r 15) .xzr,
    regOp .ADDS (r 8) (r 8) (r 10),
    .addSubCarry .W64 .ADD (r 10) (r 11) .xzr,
    .dataProc3 .W64 .MADD (r 9) (r 5) (r 15) .xzr,
    .dataProc3 .W64 .UMULH (r 11) (r 5) (r 15) .xzr,
    regOp .ADDS (r 9) (r 9) (r 10),
    .addSubCarry .W64 .ADD (r 10) (r 11) .xzr,
    .moveWide .W64 .MOVN (r 11) 0 0,
    .addSubImm .W64 .SUBS .xzr (r 10) 0 false,
    .condSelect .W64 .CSEL (r 6) (r 6) (r 11) .EQ,
    .condSelect .W64 .CSEL (r 7) (r 7) (r 11) .EQ,
    .condSelect .W64 .CSEL (r 8) (r 8) (r 11) .EQ,
    .condSelect .W64 .CSEL (r 9) (r 9) (r 11) .EQ,
    readField 12 0 32,
    regOp .SUBS .xzr (r 12) (r 6),
    readField 12 0 40,
    .addSubCarry .W64 .SUBS .xzr (r 12) (r 7),
    readField 12 0 48,
    .addSubCarry .W64 .SUBS .xzr (r 12) (r 8),
    readField 12 0 56,
    .addSubCarry .W64 .SUBS .xzr (r 12) (r 9),
    movZ 10 1,
    .condSelect .W64 .CSEL (r 9) (r 10) .xzr .CC,
    publish 9 1 0,
    movZ 0 0,
    retInst]

theorem decoded (i : Fin 100) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 400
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 100} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 400 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 400 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 100}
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

private theorem Ready.advance (h : Ready e m a n i s) (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 17)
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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 100)
    (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 17) (v : BitVec 64)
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
    (src base : Nat) (d : Nat) (filled : Filled m a n s.mem.read8) (hn : n < 1) (hi : i < 100) (fetchOp : (instrs)[i]! = publish src base (addr d))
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

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 100)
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

private theorem silent (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 100)
    {t : State} (op : Instr) (dec : (instrs)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (obs : event op s = quiet e i) : Fragment e s t (quiet e i) := by
  apply one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [dec];assumption


private theorem condCS (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y ≤ x) := by
  change (AddWithCarry64 x (~~~y) true).2.c = _
  rw [subC]
  simp only [BitVec.le_def]

private theorem mulStep (p : Program) (s : State) (d x y : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r d) (r x) (r y) .xzr) s =
      (put s d (get s x * get s y)).advancePC := by
  change (put s d (0#64 + get s x * get s y)).advancePC = _
  rw [BitVec.zero_add]

private theorem upperStep (p : Program) (s : State) (d x y : Nat) :
    p.evalInst (.dataProc3 .W64 .UMULH (r d) (r x) (r y) .xzr) s =
      (put s d (mulHi (get s x) (get s y))).advancePC := by
  have mulProof (a b : Limb) :
      ((a.zeroExtend 128 * b.zeroExtend 128) >>> (64 : Nat)).truncate 64 = mulHi a b := by
    have h : a.toNat * b.toNat < 2^128 := by have h := prodBound a b 0;unfold prodN radix at h;omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      BitVec.toNat_mul,BitVec.zeroExtend,Nat.mod_eq_of_lt (show a.toNat < 2^128 by omega),
      Nat.mod_eq_of_lt (show b.toNat < 2^128 by omega),Nat.mod_eq_of_lt h,Nat.shiftRight_eq_div_pow,
      mulHi,BitVec.toNat_ofNat,radix]
  exact congrArg (fun v => (put s d v).advancePC) (mulProof (get s x) (get s y))

private theorem adcResult (x : Limb) (b : Bool) :
    (AddWithCarry64 x 0 b).1 = x + addr b.toNat := by
  apply BitVec.eq_of_toNat_eq
  cases b <;> simp only [AddWithCarry64,ite_true,Bool.false_eq_true,ite_false,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.zeroExtend,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (0 : Limb).toNat = 0 from rfl,show true.toNat = 1 from rfl,show false.toNat = 0 from rfl] <;> omega

private theorem addFlag (x y : Limb) :
    (AddWithCarry64 x y false).2.c = decide (radix ≤ x.toNat + y.toNat) := by
  simp only [AddWithCarry64,Bool.false_eq_true,ite_false]
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,radix]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private abbrev bidRest0 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 0) (remainder (word m a 8) (remainder (word m a 16) (remainder (word m a 24) 0))))
private abbrev bidRest1 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 8) (remainder (word m a 16) (remainder (word m a 24) 0)))
private abbrev bidRest2 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 16) (remainder (word m a 24) 0))
private abbrev bidRest3 (m : Lantern.Reference.Memory) (a : Args) := (remainder (word m a 24) 0)
private abbrev bidDigit0 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 0) (bidRest1 m a))
private abbrev bidDigit1 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 8) (bidRest2 m a))
private abbrev bidDigit2 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 16) (bidRest3 m a))
private abbrev bidDigit3 (m : Lantern.Reference.Memory) (a : Args) := (quotient (word m a 24) 0)
private abbrev bidCarry0 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit0 m a) (word m a 64) 0)
private abbrev bidCarry1 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit1 m a) (word m a 64) (bidCarry0 m a))
private abbrev bidCarry2 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit2 m a) (word m a 64) (bidCarry1 m a))
private abbrev bidCarry3 (m : Lantern.Reference.Memory) (a : Args) := (high (bidDigit3 m a) (word m a 64) (bidCarry2 m a))
private abbrev bidLimb0 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit0 m a) (word m a 64) 0)
private abbrev bidLimb1 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit1 m a) (word m a 64) (bidCarry0 m a))
private abbrev bidLimb2 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit2 m a) (word m a 64) (bidCarry1 m a))
private abbrev bidLimb3 (m : Lantern.Reference.Memory) (a : Args) := (low (bidDigit3 m a) (word m a 64) (bidCarry2 m a))
private abbrev bidThreshold0 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb0 m a))
private abbrev bidThreshold1 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb1 m a))
private abbrev bidThreshold2 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb2 m a))
private abbrev bidThreshold3 (m : Lantern.Reference.Memory) (a : Args) := (fill (bidCarry3 m a) (bidLimb3 m a))
private abbrev bidBorrow0 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 32) (bidThreshold0 m a) false)
private abbrev bidBorrow1 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 40) (bidThreshold1 m a) (bidBorrow0 m a))
private abbrev bidBorrow2 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 48) (bidThreshold2 m a) (bidBorrow1 m a))
private abbrev bidBorrow3 (m : Lantern.Reference.Memory) (a : Args) := (borrow (word m a 56) (bidThreshold3 m a) (bidBorrow2 m a))

private theorem Ready.withFlags (h : Ready e m a n i s) (p : PState) :
    Ready e m a n i (s.setPState p) :=
  ⟨h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.args,h.read,h.write,h.filled⟩

private theorem adcStep (p : Program) (s : State) (d x : Nat) :
    p.evalInst (.addSubCarry .W64 .ADD (r d) (r x) .xzr) s =
    (put s d (get s x + addr s.pstate.c.toNat)).advancePC := by
  change (put s d (AddWithCarry64 (get s x) 0 s.pstate.c).1).advancePC = _
  rw [adcResult]

private theorem chooseStep (p : Program) (s : State) (d x : Nat) (y : Arm64.Reg) (cc : CondCode) :
    p.evalInst (.condSelect .W64 .CSEL (r d) (r x) y cc) s =
    (put s d (if ConditionHolds cc s.pstate then get s x else s.readReg64 y)).advancePC := by
  by_cases hc : ConditionHolds cc s.pstate = true <;>
    simp [Program.evalInst,execInstWithSvc,execCondSelect,State.writeReg,State.readReg,hc] <;> rfl

private theorem subFlag (x y : Limb) (b : Bool) :
    (AddWithCarry64 x (~~~y) (!b)).2.c = !borrow x y b := by
  cases b <;> simp only [AddWithCarry64,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,borrow]
  all_goals
    rw [BitVec.msb_eq_decide]
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.toNat_add,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      BitVec.toNat_not,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
      show true.toNat = 1 by rfl,show false.toNat = 0 by rfl]
    omega

private theorem part95 (ha : admitted e m a) (he : Entry m a)
    {s95 : State} (H95 : Ready e m a 0 95 s95) (M95 : s95.mem.read8 = m)
    (result : Bool) (C95 : s95.pstate.c = !result) (ok : flag result = addr (value m a 0))
    : Runs e m a s95
      ([quiet e 95, quiet e 96, wr e 97 a.out, quiet e 98, quiet e 99]) := by
  refine register ha H95 (by decide) 10 (by decide) (by decide) (1) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H95.pc,H95.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 10 1) s95 = _
    rfl
  intro s96 H96 mem96 R96_10 ps96 keep96
  have M96 : s96.mem.read8 = m := by rw [mem96];exact M95
  have C96 : ConditionHolds .CC s96.pstate = result := by
    rw [ps96];change (!s95.pstate.c) = _;rw [C95,Bool.not_not]
  refine register ha H96 (by decide) 9 (by decide) (by decide) ((flag (result))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 9) (r 10) .xzr .CC) s96 = _
    rw [chooseStep,C96,R96_10,show s96.readReg64 .xzr = 0 from rfl]
    cases result <;> rfl
  intro s97 H97 mem97 R97_9 ps97 keep97
  have M97 : s97.mem.read8 = m := by rw [mem97];exact M96
  have W0 : get s97 9 = addr (value m a 0) := R97_9.trans ok
  have c97 : Filled m a 0 s97.mem.read8 := by rw [M97];exact empty ..
  refine store ha he H97 9 1 0 c97 (by decide) (by decide) rfl ?_ W0 _ ?_
  · rw [show get s97 1 = addr a.out from H97.arg ha 1 (by decide),BitVec.add_zero];rfl
  intro s98 H98 _ c98
  exact done ha 98 0 (by decide) rfl rfl s98 H98.pc H98.running H98.sp H98.fp H98.saved
    H98.loaded ⟨c98.finish he,c98.frame⟩

private theorem part87 (ha : admitted e m a) (he : Entry m a) (d0 d1 d2 d3 : Limb)
    (ok : flag (borrow (word m a 56) d3 (borrow (word m a 48) d2 (borrow (word m a 40) d1 (borrow (word m a 32) d0 false)))) = addr (value m a 0))
    {s87 : State} (H87 : Ready e m a 0 87 s87) (M87 : s87.mem.read8 = m)
    (R87_6 : get s87 6 = (d0))
    (R87_7 : get s87 7 = (d1))
    (R87_8 : get s87 8 = (d2))
    (R87_9 : get s87 9 = (d3))
    : Runs e m a s87
      ([rd e 87 (a.view+32) 8, quiet e 88, rd e 89 (a.view+40) 8, quiet e 90, rd e 91 (a.view+48) 8,
    quiet e 92, rd e 93 (a.view+56) 8, quiet e 94, quiet e 95, quiet e 96,
    wr e 97 a.out, quiet e 98, quiet e 99]) := by
  have ptr87 : get s87 0 + 32 = addr (a.view+32) := by
    rw [show get s87 0 = addr a.view from H87.arg ha 0 (by decide),show (32 : Limb) = addr 32 from rfl,← BitVec.ofNat_add]
  have read87 := H87.readWord (show Fits (a.view+32) 8 from he.input (by decide : 4 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H87 (by decide) 12 (by decide) (by decide) ((word m a 32)) rfl rfl ?_
    [⟨false,addr (a.view+32),8⟩] (Event.mk.injEq .. |>.mpr ⟨H87.pc,H87.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr87,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 12 0 32) s87 = _
    rw [loadField _ _ _ _ _ (by rw [ptr87];exact read87.1),ptr87,read87.2,M87] <;> rfl
  intro s88 H88 mem88 R88_12 ps88 keep88
  have M88 : s88.mem.read8 = m := by rw [mem88];exact M87
  have R88_6 : get s88 6 = (d0) := (keep88 6 (by decide) (by decide)).trans R87_6
  have R88_7 : get s88 7 = (d1) := (keep88 7 (by decide) (by decide)).trans R87_7
  have R88_8 : get s88 8 = (d2) := (keep88 8 (by decide) (by decide)).trans R87_8
  have R88_9 : get s88 9 = (d3) := (keep88 9 (by decide) (by decide)).trans R87_9
  let s89 := (s88.setPState (AddWithCarry64 (word m a 32) (~~~(d0)) true).2).advancePC
  have H89 : Ready e m a 0 89 s89 := H88.flags (AddWithCarry64 (word m a 32) (~~~(d0)) true).2
  have S88 : e.prog.evalInst (regOp .SUBS .xzr (r 12) (r 6)) s88 = s89 := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg]
    change (s88.setPState (AddWithCarry64 (get s88 12) (~~~get s88 6) true).2).advancePC = _
    rw [R88_12,R88_6]
  refine thenRun (silent ha H88 (by decide) _ rfl rfl rfl S88 (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)) ?_
  have M89 : s89.mem.read8 = m := M88
  have C89 : s89.pstate.c = !(borrow (word m a 32) d0 false) := subFlag (word m a 32) (d0) false
  have R89_7 : get s89 7 = (d1) := R88_7
  have R89_8 : get s89 8 = (d2) := R88_8
  have R89_9 : get s89 9 = (d3) := R88_9
  have ptr89 : get s89 0 + 40 = addr (a.view+40) := by
    rw [show get s89 0 = addr a.view from H89.arg ha 0 (by decide),show (40 : Limb) = addr 40 from rfl,← BitVec.ofNat_add]
  have read89 := H89.readWord (show Fits (a.view+40) 8 from he.input (by decide : 5 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H89 (by decide) 12 (by decide) (by decide) ((word m a 40)) rfl rfl ?_
    [⟨false,addr (a.view+40),8⟩] (Event.mk.injEq .. |>.mpr ⟨H89.pc,H89.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr89,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 12 0 40) s89 = _
    rw [loadField _ _ _ _ _ (by rw [ptr89];exact read89.1),ptr89,read89.2,M89] <;> rfl
  intro s90 H90 mem90 R90_12 ps90 keep90
  have M90 : s90.mem.read8 = m := by rw [mem90];exact M89
  have C90 : s90.pstate.c = !(borrow (word m a 32) d0 false) := by rw [ps90,C89]
  have R90_7 : get s90 7 = (d1) := (keep90 7 (by decide) (by decide)).trans R89_7
  have R90_8 : get s90 8 = (d2) := (keep90 8 (by decide) (by decide)).trans R89_8
  have R90_9 : get s90 9 = (d3) := (keep90 9 (by decide) (by decide)).trans R89_9
  let s91 := (s90.setPState (AddWithCarry64 (word m a 40) (~~~(d1)) (!(borrow (word m a 32) d0 false))).2).advancePC
  have H91 : Ready e m a 0 91 s91 := H90.flags (AddWithCarry64 (word m a 40) (~~~(d1)) (!(borrow (word m a 32) d0 false))).2
  have S90 : e.prog.evalInst (.addSubCarry .W64 .SUBS .xzr (r 12) (r 7)) s90 = s91 := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg]
    change (s90.setPState (AddWithCarry64 (get s90 12) (~~~get s90 7) s90.pstate.c).2).advancePC = _
    rw [R90_12,R90_7,C90]
  refine thenRun (silent ha H90 (by decide) _ rfl rfl rfl S90 (Event.mk.injEq .. |>.mpr ⟨H90.pc,H90.sp,rfl,rfl⟩)) ?_
  have M91 : s91.mem.read8 = m := M90
  have C91 : s91.pstate.c = !(borrow (word m a 40) d1 (borrow (word m a 32) d0 false)) := subFlag (word m a 40) (d1) ((borrow (word m a 32) d0 false))
  have R91_8 : get s91 8 = (d2) := R90_8
  have R91_9 : get s91 9 = (d3) := R90_9
  have ptr91 : get s91 0 + 48 = addr (a.view+48) := by
    rw [show get s91 0 = addr a.view from H91.arg ha 0 (by decide),show (48 : Limb) = addr 48 from rfl,← BitVec.ofNat_add]
  have read91 := H91.readWord (show Fits (a.view+48) 8 from he.input (by decide : 6 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H91 (by decide) 12 (by decide) (by decide) ((word m a 48)) rfl rfl ?_
    [⟨false,addr (a.view+48),8⟩] (Event.mk.injEq .. |>.mpr ⟨H91.pc,H91.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr91,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 12 0 48) s91 = _
    rw [loadField _ _ _ _ _ (by rw [ptr91];exact read91.1),ptr91,read91.2,M91] <;> rfl
  intro s92 H92 mem92 R92_12 ps92 keep92
  have M92 : s92.mem.read8 = m := by rw [mem92];exact M91
  have C92 : s92.pstate.c = !(borrow (word m a 40) d1 (borrow (word m a 32) d0 false)) := by rw [ps92,C91]
  have R92_8 : get s92 8 = (d2) := (keep92 8 (by decide) (by decide)).trans R91_8
  have R92_9 : get s92 9 = (d3) := (keep92 9 (by decide) (by decide)).trans R91_9
  let s93 := (s92.setPState (AddWithCarry64 (word m a 48) (~~~(d2)) (!(borrow (word m a 40) d1 (borrow (word m a 32) d0 false)))).2).advancePC
  have H93 : Ready e m a 0 93 s93 := H92.flags (AddWithCarry64 (word m a 48) (~~~(d2)) (!(borrow (word m a 40) d1 (borrow (word m a 32) d0 false)))).2
  have S92 : e.prog.evalInst (.addSubCarry .W64 .SUBS .xzr (r 12) (r 8)) s92 = s93 := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg]
    change (s92.setPState (AddWithCarry64 (get s92 12) (~~~get s92 8) s92.pstate.c).2).advancePC = _
    rw [R92_12,R92_8,C92]
  refine thenRun (silent ha H92 (by decide) _ rfl rfl rfl S92 (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩)) ?_
  have M93 : s93.mem.read8 = m := M92
  have C93 : s93.pstate.c = !(borrow (word m a 48) d2 (borrow (word m a 40) d1 (borrow (word m a 32) d0 false))) := subFlag (word m a 48) (d2) ((borrow (word m a 40) d1 (borrow (word m a 32) d0 false)))
  have R93_9 : get s93 9 = (d3) := R92_9
  have ptr93 : get s93 0 + 56 = addr (a.view+56) := by
    rw [show get s93 0 = addr a.view from H93.arg ha 0 (by decide),show (56 : Limb) = addr 56 from rfl,← BitVec.ofNat_add]
  have read93 := H93.readWord (show Fits (a.view+56) 8 from he.input (by decide : 7 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H93 (by decide) 12 (by decide) (by decide) ((word m a 56)) rfl rfl ?_
    [⟨false,addr (a.view+56),8⟩] (Event.mk.injEq .. |>.mpr ⟨H93.pc,H93.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr93,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 12 0 56) s93 = _
    rw [loadField _ _ _ _ _ (by rw [ptr93];exact read93.1),ptr93,read93.2,M93] <;> rfl
  intro s94 H94 mem94 R94_12 ps94 keep94
  have M94 : s94.mem.read8 = m := by rw [mem94];exact M93
  have C94 : s94.pstate.c = !(borrow (word m a 48) d2 (borrow (word m a 40) d1 (borrow (word m a 32) d0 false))) := by rw [ps94,C93]
  have R94_9 : get s94 9 = (d3) := (keep94 9 (by decide) (by decide)).trans R93_9
  let s95 := (s94.setPState (AddWithCarry64 (word m a 56) (~~~(d3)) (!(borrow (word m a 48) d2 (borrow (word m a 40) d1 (borrow (word m a 32) d0 false))))).2).advancePC
  have H95 : Ready e m a 0 95 s95 := H94.flags (AddWithCarry64 (word m a 56) (~~~(d3)) (!(borrow (word m a 48) d2 (borrow (word m a 40) d1 (borrow (word m a 32) d0 false))))).2
  have S94 : e.prog.evalInst (.addSubCarry .W64 .SUBS .xzr (r 12) (r 9)) s94 = s95 := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg]
    change (s94.setPState (AddWithCarry64 (get s94 12) (~~~get s94 9) s94.pstate.c).2).advancePC = _
    rw [R94_12,R94_9,C94]
  refine thenRun (silent ha H94 (by decide) _ rfl rfl rfl S94 (Event.mk.injEq .. |>.mpr ⟨H94.pc,H94.sp,rfl,rfl⟩)) ?_
  have M95 : s95.mem.read8 = m := M94
  have C95 : s95.pstate.c = !(borrow (word m a 56) d3 (borrow (word m a 48) d2 (borrow (word m a 40) d1 (borrow (word m a 32) d0 false)))) := subFlag (word m a 56) (d3) ((borrow (word m a 48) d2 (borrow (word m a 40) d1 (borrow (word m a 32) d0 false))))
  exact part95 ha he H95 M95 _ C95 ok

private theorem part81 (ha : admitted e m a) (he : Entry m a) (cap l0 l1 l2 l3 : Limb)
    (ok : flag (borrow (word m a 56) (fill cap l3) (borrow (word m a 48) (fill cap l2) (borrow (word m a 40) (fill cap l1) (borrow (word m a 32) (fill cap l0) false)))) = addr (value m a 0))
    {s81 : State} (H81 : Ready e m a 0 81 s81) (M81 : s81.mem.read8 = m)
    (R81_6 : get s81 6 = (l0))
    (R81_7 : get s81 7 = (l1))
    (R81_8 : get s81 8 = (l2))
    (R81_9 : get s81 9 = (l3))
    (R81_10 : get s81 10 = (cap))
    : Runs e m a s81
      ([quiet e 81, quiet e 82, quiet e 83, quiet e 84, quiet e 85,
    quiet e 86, rd e 87 (a.view+32) 8, quiet e 88, rd e 89 (a.view+40) 8, quiet e 90,
    rd e 91 (a.view+48) 8, quiet e 92, rd e 93 (a.view+56) 8, quiet e 94, quiet e 95,
    quiet e 96, wr e 97 a.out, quiet e 98, quiet e 99]) := by
  refine register ha H81 (by decide) 11 (by decide) (by decide) (-1) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H81.pc,H81.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.moveWide .W64 .MOVN (r 11) 0 0) s81 = _
    rfl
  intro s82 H82 mem82 R82_11 ps82 keep82
  have M82 : s82.mem.read8 = m := by rw [mem82];exact M81
  have R82_6 : get s82 6 = (l0) := (keep82 6 (by decide) (by decide)).trans R81_6
  have R82_7 : get s82 7 = (l1) := (keep82 7 (by decide) (by decide)).trans R81_7
  have R82_8 : get s82 8 = (l2) := (keep82 8 (by decide) (by decide)).trans R81_8
  have R82_9 : get s82 9 = (l3) := (keep82 9 (by decide) (by decide)).trans R81_9
  have R82_10 : get s82 10 = (cap) := (keep82 10 (by decide) (by decide)).trans R81_10
  let s83 := (s82.setPState (AddWithCarry64 (cap) (~~~0) true).2).advancePC
  have H83 : Ready e m a 0 83 s83 := H82.flags (AddWithCarry64 (cap) (~~~0) true).2
  have S82 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 10) 0 false) s82 = s83 := by
    change (s82.setPState (AddWithCarry64 (get s82 10) (~~~0) true).2).advancePC = _
    rw [R82_10]
  refine thenRun (silent ha H82 (by decide) _ rfl rfl rfl S82 (Event.mk.injEq .. |>.mpr ⟨H82.pc,H82.sp,rfl,rfl⟩)) ?_
  have M83 : s83.mem.read8 = m := M82
  have C83 : ConditionHolds .EQ s83.pstate = decide ((cap) = 0) := condEQ ..
  have R83_6 : get s83 6 = (l0) := R82_6
  have R83_7 : get s83 7 = (l1) := R82_7
  have R83_8 : get s83 8 = (l2) := R82_8
  have R83_9 : get s83 9 = (l3) := R82_9
  have R83_11 : get s83 11 = -1 := R82_11
  refine register ha H83 (by decide) 6 (by decide) (by decide) ((fill cap l0)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H83.pc,H83.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 6) (r 6) (r 11) .EQ) s83 = _
    rw [chooseStep,C83,R83_6,show s83.readReg64 (r 11) = -1 from R83_11]
    simp only [fill,decide_eq_true_eq]
  intro s84 H84 mem84 R84_6 ps84 keep84
  have M84 : s84.mem.read8 = m := by rw [mem84];exact M83
  have C84 : ConditionHolds .EQ s84.pstate = decide (cap = 0) := by rw [ps84,C83]
  have R84_7 : get s84 7 = (l1) := (keep84 7 (by decide) (by decide)).trans R83_7
  have R84_8 : get s84 8 = (l2) := (keep84 8 (by decide) (by decide)).trans R83_8
  have R84_9 : get s84 9 = (l3) := (keep84 9 (by decide) (by decide)).trans R83_9
  have R84_11 : get s84 11 = -1 := (keep84 11 (by decide) (by decide)).trans R83_11
  refine register ha H84 (by decide) 7 (by decide) (by decide) ((fill cap l1)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 7) (r 7) (r 11) .EQ) s84 = _
    rw [chooseStep,C84,R84_7,show s84.readReg64 (r 11) = -1 from R84_11]
    simp only [fill,decide_eq_true_eq]
  intro s85 H85 mem85 R85_7 ps85 keep85
  have M85 : s85.mem.read8 = m := by rw [mem85];exact M84
  have C85 : ConditionHolds .EQ s85.pstate = decide (cap = 0) := by rw [ps85,C84]
  have R85_6 : get s85 6 = (fill cap l0) := (keep85 6 (by decide) (by decide)).trans R84_6
  have R85_8 : get s85 8 = (l2) := (keep85 8 (by decide) (by decide)).trans R84_8
  have R85_9 : get s85 9 = (l3) := (keep85 9 (by decide) (by decide)).trans R84_9
  have R85_11 : get s85 11 = -1 := (keep85 11 (by decide) (by decide)).trans R84_11
  refine register ha H85 (by decide) 8 (by decide) (by decide) ((fill cap l2)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H85.pc,H85.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 8) (r 8) (r 11) .EQ) s85 = _
    rw [chooseStep,C85,R85_8,show s85.readReg64 (r 11) = -1 from R85_11]
    simp only [fill,decide_eq_true_eq]
  intro s86 H86 mem86 R86_8 ps86 keep86
  have M86 : s86.mem.read8 = m := by rw [mem86];exact M85
  have C86 : ConditionHolds .EQ s86.pstate = decide (cap = 0) := by rw [ps86,C85]
  have R86_6 : get s86 6 = (fill cap l0) := (keep86 6 (by decide) (by decide)).trans R85_6
  have R86_7 : get s86 7 = (fill cap l1) := (keep86 7 (by decide) (by decide)).trans R85_7
  have R86_9 : get s86 9 = (l3) := (keep86 9 (by decide) (by decide)).trans R85_9
  have R86_11 : get s86 11 = -1 := (keep86 11 (by decide) (by decide)).trans R85_11
  refine register ha H86 (by decide) 9 (by decide) (by decide) ((fill cap l3)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H86.pc,H86.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 9) (r 9) (r 11) .EQ) s86 = _
    rw [chooseStep,C86,R86_9,show s86.readReg64 (r 11) = -1 from R86_11]
    simp only [fill,decide_eq_true_eq]
  intro s87 H87 mem87 R87_9 ps87 keep87
  have M87 : s87.mem.read8 = m := by rw [mem87];exact M86
  have R87_6 : get s87 6 = (fill cap l0) := (keep87 6 (by decide) (by decide)).trans R86_6
  have R87_7 : get s87 7 = (fill cap l1) := (keep87 7 (by decide) (by decide)).trans R86_7
  have R87_8 : get s87 8 = (fill cap l2) := (keep87 8 (by decide) (by decide)).trans R86_8
  exact part87 ha he (fill cap l0) (fill cap l1) (fill cap l2) (fill cap l3) ok H87 M87 R87_6 R87_7 R87_8 R87_9

private theorem part66 (ha : admitted e m a) (he : Entry m a)
    {s66 : State} (H66 : Ready e m a 0 66 s66) (M66 : s66.mem.read8 = m)
    (R66_2 : get s66 2 = (bidDigit0 m a))
    (R66_3 : get s66 3 = (bidDigit1 m a))
    (R66_4 : get s66 4 = (bidDigit2 m a))
    (R66_5 : get s66 5 = (bidDigit3 m a))
    : Runs e m a s66
      ([rd e 66 (a.view+64) 8, quiet e 67, quiet e 68, quiet e 69, quiet e 70,
    quiet e 71, quiet e 72, quiet e 73, quiet e 74, quiet e 75,
    quiet e 76, quiet e 77, quiet e 78, quiet e 79, quiet e 80,
    quiet e 81, quiet e 82, quiet e 83, quiet e 84, quiet e 85,
    quiet e 86, rd e 87 (a.view+32) 8, quiet e 88, rd e 89 (a.view+40) 8, quiet e 90,
    rd e 91 (a.view+48) 8, quiet e 92, rd e 93 (a.view+56) 8, quiet e 94, quiet e 95,
    quiet e 96, wr e 97 a.out, quiet e 98, quiet e 99]) := by
  have ptr66 : get s66 0 + 64 = addr (a.view+64) := by
    rw [show get s66 0 = addr a.view from H66.arg ha 0 (by decide),show (64 : Limb) = addr 64 from rfl,← BitVec.ofNat_add]
  have read66 := H66.readWord (show Fits (a.view+64) 8 from he.input (by decide : 8 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H66 (by decide) 15 (by decide) (by decide) ((word m a 64)) rfl rfl ?_
    [⟨false,addr (a.view+64),8⟩] (Event.mk.injEq .. |>.mpr ⟨H66.pc,H66.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr66,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 15 0 64) s66 = _
    rw [loadField _ _ _ _ _ (by rw [ptr66];exact read66.1),ptr66,read66.2,M66] <;> rfl
  intro s67 H67 mem67 R67_15 ps67 keep67
  have M67 : s67.mem.read8 = m := by rw [mem67];exact M66
  have R67_2 : get s67 2 = (bidDigit0 m a) := (keep67 2 (by decide) (by decide)).trans R66_2
  have R67_3 : get s67 3 = (bidDigit1 m a) := (keep67 3 (by decide) (by decide)).trans R66_3
  have R67_4 : get s67 4 = (bidDigit2 m a) := (keep67 4 (by decide) (by decide)).trans R66_4
  have R67_5 : get s67 5 = (bidDigit3 m a) := (keep67 5 (by decide) (by decide)).trans R66_5
  refine register ha H67 (by decide) 6 (by decide) (by decide) ((bidLimb0 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H67.pc,H67.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 6) (r 2) (r 15) .xzr) s67 = _
    rw [mulStep,R67_2,R67_15,low0] <;> rfl
  intro s68 H68 mem68 R68_6 ps68 keep68
  have M68 : s68.mem.read8 = m := by rw [mem68];exact M67
  have R68_2 : get s68 2 = (bidDigit0 m a) := (keep68 2 (by decide) (by decide)).trans R67_2
  have R68_3 : get s68 3 = (bidDigit1 m a) := (keep68 3 (by decide) (by decide)).trans R67_3
  have R68_4 : get s68 4 = (bidDigit2 m a) := (keep68 4 (by decide) (by decide)).trans R67_4
  have R68_5 : get s68 5 = (bidDigit3 m a) := (keep68 5 (by decide) (by decide)).trans R67_5
  have R68_15 : get s68 15 = (word m a 64) := (keep68 15 (by decide) (by decide)).trans R67_15
  refine register ha H68 (by decide) 10 (by decide) (by decide) ((bidCarry0 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .UMULH (r 10) (r 2) (r 15) .xzr) s68 = _
    rw [upperStep,R68_2,R68_15,high0] <;> rfl
  intro s69 H69 mem69 R69_10 ps69 keep69
  have M69 : s69.mem.read8 = m := by rw [mem69];exact M68
  have R69_3 : get s69 3 = (bidDigit1 m a) := (keep69 3 (by decide) (by decide)).trans R68_3
  have R69_4 : get s69 4 = (bidDigit2 m a) := (keep69 4 (by decide) (by decide)).trans R68_4
  have R69_5 : get s69 5 = (bidDigit3 m a) := (keep69 5 (by decide) (by decide)).trans R68_5
  have R69_6 : get s69 6 = (bidLimb0 m a) := (keep69 6 (by decide) (by decide)).trans R68_6
  have R69_15 : get s69 15 = (word m a 64) := (keep69 15 (by decide) (by decide)).trans R68_15
  refine register ha H69 (by decide) 7 (by decide) (by decide) ((mulLo (bidDigit1 m a) (word m a 64))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H69.pc,H69.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 7) (r 3) (r 15) .xzr) s69 = _
    rw [mulStep,R69_3,R69_15] <;> rfl
  intro s70 H70 mem70 R70_7 ps70 keep70
  have M70 : s70.mem.read8 = m := by rw [mem70];exact M69
  have R70_3 : get s70 3 = (bidDigit1 m a) := (keep70 3 (by decide) (by decide)).trans R69_3
  have R70_4 : get s70 4 = (bidDigit2 m a) := (keep70 4 (by decide) (by decide)).trans R69_4
  have R70_5 : get s70 5 = (bidDigit3 m a) := (keep70 5 (by decide) (by decide)).trans R69_5
  have R70_6 : get s70 6 = (bidLimb0 m a) := (keep70 6 (by decide) (by decide)).trans R69_6
  have R70_10 : get s70 10 = (bidCarry0 m a) := (keep70 10 (by decide) (by decide)).trans R69_10
  have R70_15 : get s70 15 = (word m a 64) := (keep70 15 (by decide) (by decide)).trans R69_15
  refine register ha H70 (by decide) 11 (by decide) (by decide) ((mulHi (bidDigit1 m a) (word m a 64))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H70.pc,H70.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .UMULH (r 11) (r 3) (r 15) .xzr) s70 = _
    rw [upperStep,R70_3,R70_15] <;> rfl
  intro s71 H71 mem71 R71_11 ps71 keep71
  have M71 : s71.mem.read8 = m := by rw [mem71];exact M70
  have R71_4 : get s71 4 = (bidDigit2 m a) := (keep71 4 (by decide) (by decide)).trans R70_4
  have R71_5 : get s71 5 = (bidDigit3 m a) := (keep71 5 (by decide) (by decide)).trans R70_5
  have R71_6 : get s71 6 = (bidLimb0 m a) := (keep71 6 (by decide) (by decide)).trans R70_6
  have R71_7 : get s71 7 = (mulLo (bidDigit1 m a) (word m a 64)) := (keep71 7 (by decide) (by decide)).trans R70_7
  have R71_10 : get s71 10 = (bidCarry0 m a) := (keep71 10 (by decide) (by decide)).trans R70_10
  have R71_15 : get s71 15 = (word m a 64) := (keep71 15 (by decide) (by decide)).trans R70_15
  let s72 := ((put s71 7 (bidLimb1 m a)).setPState (AddWithCarry64 (mulLo (bidDigit1 m a) (word m a 64)) (bidCarry0 m a) false).2).advancePC
  have H72 : Ready e m a 0 72 s72 := (H71.advance 7 (by decide) (by decide) (bidLimb1 m a)).withFlags (AddWithCarry64 (mulLo (bidDigit1 m a) (word m a 64)) (bidCarry0 m a) false).2
  have S71 : e.prog.evalInst (regOp .ADDS (r 7) (r 7) (r 10)) s71 = s72 := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg]
    change ((put s71 7 (AddWithCarry64 (get s71 7) (get s71 10) false).1).setPState
        (AddWithCarry64 (get s71 7) (get s71 10) false).2).advancePC = _
    rw [R71_7,R71_10,addWithCarry64_false_res]
    exact congrArg (fun z => ((put s71 7 z).setPState (AddWithCarry64 (mulLo (bidDigit1 m a) (word m a 64)) (bidCarry0 m a) false).2).advancePC) (lowEq ..)
  refine thenRun (silent ha H71 (by decide) _ rfl rfl rfl S71 (Event.mk.injEq .. |>.mpr ⟨H71.pc,H71.sp,rfl,rfl⟩)) ?_
  have M72 : s72.mem.read8 = m := M71
  have C72 : s72.pstate.c = decide (radix ≤ (mulLo (bidDigit1 m a) (word m a 64)).toNat + (bidCarry0 m a).toNat) := addFlag ..
  have R72_7 : get s72 7 = (bidLimb1 m a) := getPutSame _ _ _ (by decide)
  have R72_4 : get s72 4 = (bidDigit2 m a) := (getPutOther s71 4 7 (bidLimb1 m a) (by decide)).trans R71_4
  have R72_5 : get s72 5 = (bidDigit3 m a) := (getPutOther s71 5 7 (bidLimb1 m a) (by decide)).trans R71_5
  have R72_6 : get s72 6 = (bidLimb0 m a) := (getPutOther s71 6 7 (bidLimb1 m a) (by decide)).trans R71_6
  have R72_11 : get s72 11 = (mulHi (bidDigit1 m a) (word m a 64)) := (getPutOther s71 11 7 (bidLimb1 m a) (by decide)).trans R71_11
  have R72_15 : get s72 15 = (word m a 64) := (getPutOther s71 15 7 (bidLimb1 m a) (by decide)).trans R71_15
  refine register ha H72 (by decide) 10 (by decide) (by decide) ((bidCarry1 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubCarry .W64 .ADD (r 10) (r 11) .xzr) s72 = _
    rw [adcStep,R72_11,C72,highEq] <;> rfl
  intro s73 H73 mem73 R73_10 ps73 keep73
  have M73 : s73.mem.read8 = m := by rw [mem73];exact M72
  have R73_4 : get s73 4 = (bidDigit2 m a) := (keep73 4 (by decide) (by decide)).trans R72_4
  have R73_5 : get s73 5 = (bidDigit3 m a) := (keep73 5 (by decide) (by decide)).trans R72_5
  have R73_6 : get s73 6 = (bidLimb0 m a) := (keep73 6 (by decide) (by decide)).trans R72_6
  have R73_7 : get s73 7 = (bidLimb1 m a) := (keep73 7 (by decide) (by decide)).trans R72_7
  have R73_15 : get s73 15 = (word m a 64) := (keep73 15 (by decide) (by decide)).trans R72_15
  refine register ha H73 (by decide) 8 (by decide) (by decide) ((mulLo (bidDigit2 m a) (word m a 64))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H73.pc,H73.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 8) (r 4) (r 15) .xzr) s73 = _
    rw [mulStep,R73_4,R73_15] <;> rfl
  intro s74 H74 mem74 R74_8 ps74 keep74
  have M74 : s74.mem.read8 = m := by rw [mem74];exact M73
  have R74_4 : get s74 4 = (bidDigit2 m a) := (keep74 4 (by decide) (by decide)).trans R73_4
  have R74_5 : get s74 5 = (bidDigit3 m a) := (keep74 5 (by decide) (by decide)).trans R73_5
  have R74_6 : get s74 6 = (bidLimb0 m a) := (keep74 6 (by decide) (by decide)).trans R73_6
  have R74_7 : get s74 7 = (bidLimb1 m a) := (keep74 7 (by decide) (by decide)).trans R73_7
  have R74_10 : get s74 10 = (bidCarry1 m a) := (keep74 10 (by decide) (by decide)).trans R73_10
  have R74_15 : get s74 15 = (word m a 64) := (keep74 15 (by decide) (by decide)).trans R73_15
  refine register ha H74 (by decide) 11 (by decide) (by decide) ((mulHi (bidDigit2 m a) (word m a 64))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H74.pc,H74.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .UMULH (r 11) (r 4) (r 15) .xzr) s74 = _
    rw [upperStep,R74_4,R74_15] <;> rfl
  intro s75 H75 mem75 R75_11 ps75 keep75
  have M75 : s75.mem.read8 = m := by rw [mem75];exact M74
  have R75_5 : get s75 5 = (bidDigit3 m a) := (keep75 5 (by decide) (by decide)).trans R74_5
  have R75_6 : get s75 6 = (bidLimb0 m a) := (keep75 6 (by decide) (by decide)).trans R74_6
  have R75_7 : get s75 7 = (bidLimb1 m a) := (keep75 7 (by decide) (by decide)).trans R74_7
  have R75_8 : get s75 8 = (mulLo (bidDigit2 m a) (word m a 64)) := (keep75 8 (by decide) (by decide)).trans R74_8
  have R75_10 : get s75 10 = (bidCarry1 m a) := (keep75 10 (by decide) (by decide)).trans R74_10
  have R75_15 : get s75 15 = (word m a 64) := (keep75 15 (by decide) (by decide)).trans R74_15
  let s76 := ((put s75 8 (bidLimb2 m a)).setPState (AddWithCarry64 (mulLo (bidDigit2 m a) (word m a 64)) (bidCarry1 m a) false).2).advancePC
  have H76 : Ready e m a 0 76 s76 := (H75.advance 8 (by decide) (by decide) (bidLimb2 m a)).withFlags (AddWithCarry64 (mulLo (bidDigit2 m a) (word m a 64)) (bidCarry1 m a) false).2
  have S75 : e.prog.evalInst (regOp .ADDS (r 8) (r 8) (r 10)) s75 = s76 := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg]
    change ((put s75 8 (AddWithCarry64 (get s75 8) (get s75 10) false).1).setPState
        (AddWithCarry64 (get s75 8) (get s75 10) false).2).advancePC = _
    rw [R75_8,R75_10,addWithCarry64_false_res]
    exact congrArg (fun z => ((put s75 8 z).setPState (AddWithCarry64 (mulLo (bidDigit2 m a) (word m a 64)) (bidCarry1 m a) false).2).advancePC) (lowEq ..)
  refine thenRun (silent ha H75 (by decide) _ rfl rfl rfl S75 (Event.mk.injEq .. |>.mpr ⟨H75.pc,H75.sp,rfl,rfl⟩)) ?_
  have M76 : s76.mem.read8 = m := M75
  have C76 : s76.pstate.c = decide (radix ≤ (mulLo (bidDigit2 m a) (word m a 64)).toNat + (bidCarry1 m a).toNat) := addFlag ..
  have R76_8 : get s76 8 = (bidLimb2 m a) := getPutSame _ _ _ (by decide)
  have R76_5 : get s76 5 = (bidDigit3 m a) := (getPutOther s75 5 8 (bidLimb2 m a) (by decide)).trans R75_5
  have R76_6 : get s76 6 = (bidLimb0 m a) := (getPutOther s75 6 8 (bidLimb2 m a) (by decide)).trans R75_6
  have R76_7 : get s76 7 = (bidLimb1 m a) := (getPutOther s75 7 8 (bidLimb2 m a) (by decide)).trans R75_7
  have R76_11 : get s76 11 = (mulHi (bidDigit2 m a) (word m a 64)) := (getPutOther s75 11 8 (bidLimb2 m a) (by decide)).trans R75_11
  have R76_15 : get s76 15 = (word m a 64) := (getPutOther s75 15 8 (bidLimb2 m a) (by decide)).trans R75_15
  refine register ha H76 (by decide) 10 (by decide) (by decide) ((bidCarry2 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubCarry .W64 .ADD (r 10) (r 11) .xzr) s76 = _
    rw [adcStep,R76_11,C76,highEq] <;> rfl
  intro s77 H77 mem77 R77_10 ps77 keep77
  have M77 : s77.mem.read8 = m := by rw [mem77];exact M76
  have R77_5 : get s77 5 = (bidDigit3 m a) := (keep77 5 (by decide) (by decide)).trans R76_5
  have R77_6 : get s77 6 = (bidLimb0 m a) := (keep77 6 (by decide) (by decide)).trans R76_6
  have R77_7 : get s77 7 = (bidLimb1 m a) := (keep77 7 (by decide) (by decide)).trans R76_7
  have R77_8 : get s77 8 = (bidLimb2 m a) := (keep77 8 (by decide) (by decide)).trans R76_8
  have R77_15 : get s77 15 = (word m a 64) := (keep77 15 (by decide) (by decide)).trans R76_15
  refine register ha H77 (by decide) 9 (by decide) (by decide) ((mulLo (bidDigit3 m a) (word m a 64))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H77.pc,H77.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 5) (r 15) .xzr) s77 = _
    rw [mulStep,R77_5,R77_15] <;> rfl
  intro s78 H78 mem78 R78_9 ps78 keep78
  have M78 : s78.mem.read8 = m := by rw [mem78];exact M77
  have R78_5 : get s78 5 = (bidDigit3 m a) := (keep78 5 (by decide) (by decide)).trans R77_5
  have R78_6 : get s78 6 = (bidLimb0 m a) := (keep78 6 (by decide) (by decide)).trans R77_6
  have R78_7 : get s78 7 = (bidLimb1 m a) := (keep78 7 (by decide) (by decide)).trans R77_7
  have R78_8 : get s78 8 = (bidLimb2 m a) := (keep78 8 (by decide) (by decide)).trans R77_8
  have R78_10 : get s78 10 = (bidCarry2 m a) := (keep78 10 (by decide) (by decide)).trans R77_10
  have R78_15 : get s78 15 = (word m a 64) := (keep78 15 (by decide) (by decide)).trans R77_15
  refine register ha H78 (by decide) 11 (by decide) (by decide) ((mulHi (bidDigit3 m a) (word m a 64))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H78.pc,H78.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .UMULH (r 11) (r 5) (r 15) .xzr) s78 = _
    rw [upperStep,R78_5,R78_15] <;> rfl
  intro s79 H79 mem79 R79_11 ps79 keep79
  have M79 : s79.mem.read8 = m := by rw [mem79];exact M78
  have R79_6 : get s79 6 = (bidLimb0 m a) := (keep79 6 (by decide) (by decide)).trans R78_6
  have R79_7 : get s79 7 = (bidLimb1 m a) := (keep79 7 (by decide) (by decide)).trans R78_7
  have R79_8 : get s79 8 = (bidLimb2 m a) := (keep79 8 (by decide) (by decide)).trans R78_8
  have R79_9 : get s79 9 = (mulLo (bidDigit3 m a) (word m a 64)) := (keep79 9 (by decide) (by decide)).trans R78_9
  have R79_10 : get s79 10 = (bidCarry2 m a) := (keep79 10 (by decide) (by decide)).trans R78_10
  let s80 := ((put s79 9 (bidLimb3 m a)).setPState (AddWithCarry64 (mulLo (bidDigit3 m a) (word m a 64)) (bidCarry2 m a) false).2).advancePC
  have H80 : Ready e m a 0 80 s80 := (H79.advance 9 (by decide) (by decide) (bidLimb3 m a)).withFlags (AddWithCarry64 (mulLo (bidDigit3 m a) (word m a 64)) (bidCarry2 m a) false).2
  have S79 : e.prog.evalInst (regOp .ADDS (r 9) (r 9) (r 10)) s79 = s80 := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg]
    change ((put s79 9 (AddWithCarry64 (get s79 9) (get s79 10) false).1).setPState
        (AddWithCarry64 (get s79 9) (get s79 10) false).2).advancePC = _
    rw [R79_9,R79_10,addWithCarry64_false_res]
    exact congrArg (fun z => ((put s79 9 z).setPState (AddWithCarry64 (mulLo (bidDigit3 m a) (word m a 64)) (bidCarry2 m a) false).2).advancePC) (lowEq ..)
  refine thenRun (silent ha H79 (by decide) _ rfl rfl rfl S79 (Event.mk.injEq .. |>.mpr ⟨H79.pc,H79.sp,rfl,rfl⟩)) ?_
  have M80 : s80.mem.read8 = m := M79
  have C80 : s80.pstate.c = decide (radix ≤ (mulLo (bidDigit3 m a) (word m a 64)).toNat + (bidCarry2 m a).toNat) := addFlag ..
  have R80_9 : get s80 9 = (bidLimb3 m a) := getPutSame _ _ _ (by decide)
  have R80_6 : get s80 6 = (bidLimb0 m a) := (getPutOther s79 6 9 (bidLimb3 m a) (by decide)).trans R79_6
  have R80_7 : get s80 7 = (bidLimb1 m a) := (getPutOther s79 7 9 (bidLimb3 m a) (by decide)).trans R79_7
  have R80_8 : get s80 8 = (bidLimb2 m a) := (getPutOther s79 8 9 (bidLimb3 m a) (by decide)).trans R79_8
  have R80_11 : get s80 11 = (mulHi (bidDigit3 m a) (word m a 64)) := (getPutOther s79 11 9 (bidLimb3 m a) (by decide)).trans R79_11
  refine register ha H80 (by decide) 10 (by decide) (by decide) ((bidCarry3 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubCarry .W64 .ADD (r 10) (r 11) .xzr) s80 = _
    rw [adcStep,R80_11,C80,highEq] <;> rfl
  intro s81 H81 mem81 R81_10 ps81 keep81
  have M81 : s81.mem.read8 = m := by rw [mem81];exact M80
  have R81_6 : get s81 6 = (bidLimb0 m a) := (keep81 6 (by decide) (by decide)).trans R80_6
  have R81_7 : get s81 7 = (bidLimb1 m a) := (keep81 7 (by decide) (by decide)).trans R80_7
  have R81_8 : get s81 8 = (bidLimb2 m a) := (keep81 8 (by decide) (by decide)).trans R80_8
  have R81_9 : get s81 9 = (bidLimb3 m a) := (keep81 9 (by decide) (by decide)).trans R80_9
  exact part81 ha he (bidCarry3 m a) (bidLimb0 m a) (bidLimb1 m a) (bidLimb2 m a) (bidLimb3 m a) (congrArg addr (choice_eq m a)) H81 M81 R81_6 R81_7 R81_8 R81_9 R81_10

private theorem part50 (ha : admitted e m a) (he : Entry m a)
    {s50 : State} (H50 : Ready e m a 0 50 s50) (M50 : s50.mem.read8 = m)
    (R50_3 : get s50 3 = (bidDigit1 m a))
    (R50_4 : get s50 4 = (bidDigit2 m a))
    (R50_5 : get s50 5 = (bidDigit3 m a))
    (R50_13 : get s50 13 = (bidRest1 m a))
    (R50_14 : get s50 14 = 100)
    : Runs e m a s50
      ([rd e 50 (a.view+0) 8, quiet e 51, quiet e 52, quiet e 53, quiet e 54,
    quiet e 55, quiet e 56, quiet e 57, quiet e 58, quiet e 59,
    quiet e 60, quiet e 61, quiet e 62, quiet e 63, quiet e 64,
    quiet e 65, rd e 66 (a.view+64) 8, quiet e 67, quiet e 68, quiet e 69,
    quiet e 70, quiet e 71, quiet e 72, quiet e 73, quiet e 74,
    quiet e 75, quiet e 76, quiet e 77, quiet e 78, quiet e 79,
    quiet e 80, quiet e 81, quiet e 82, quiet e 83, quiet e 84,
    quiet e 85, quiet e 86, rd e 87 (a.view+32) 8, quiet e 88, rd e 89 (a.view+40) 8,
    quiet e 90, rd e 91 (a.view+48) 8, quiet e 92, rd e 93 (a.view+56) 8, quiet e 94,
    quiet e 95, quiet e 96, wr e 97 a.out, quiet e 98, quiet e 99]) := by
  have ptr50 : get s50 0 + 0 = addr (a.view+0) := by
    rw [show get s50 0 = addr a.view from H50.arg ha 0 (by decide),show (0 : Limb) = addr 0 from rfl,← BitVec.ofNat_add]
  have read50 := H50.readWord (show Fits (a.view+0) 8 from he.input (by decide : 0 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H50 (by decide) 10 (by decide) (by decide) ((word m a 0)) rfl rfl ?_
    [⟨false,addr (a.view+0),8⟩] (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr50,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 0) s50 = _
    rw [loadField _ _ _ _ _ (by rw [ptr50];exact read50.1),ptr50,read50.2,M50] <;> rfl
  intro s51 H51 mem51 R51_10 ps51 keep51
  have M51 : s51.mem.read8 = m := by rw [mem51];exact M50
  have R51_3 : get s51 3 = (bidDigit1 m a) := (keep51 3 (by decide) (by decide)).trans R50_3
  have R51_4 : get s51 4 = (bidDigit2 m a) := (keep51 4 (by decide) (by decide)).trans R50_4
  have R51_5 : get s51 5 = (bidDigit3 m a) := (keep51 5 (by decide) (by decide)).trans R50_5
  have R51_13 : get s51 13 = (bidRest1 m a) := (keep51 13 (by decide) (by decide)).trans R50_13
  have R51_14 : get s51 14 = 100 := (keep51 14 (by decide) (by decide)).trans R50_14
  refine register ha H51 (by decide) 9 (by decide) (by decide) ((highHalf (word m a 0))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 10 32) s51 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s51 9 (get s51 10 >>> (32 : Nat))).advancePC = _
    rw [R51_10] <;> rfl
  intro s52 H52 mem52 R52_9 ps52 keep52
  have M52 : s52.mem.read8 = m := by rw [mem52];exact M51
  have R52_3 : get s52 3 = (bidDigit1 m a) := (keep52 3 (by decide) (by decide)).trans R51_3
  have R52_4 : get s52 4 = (bidDigit2 m a) := (keep52 4 (by decide) (by decide)).trans R51_4
  have R52_5 : get s52 5 = (bidDigit3 m a) := (keep52 5 (by decide) (by decide)).trans R51_5
  have R52_10 : get s52 10 = (word m a 0) := (keep52 10 (by decide) (by decide)).trans R51_10
  have R52_13 : get s52 13 = (bidRest1 m a) := (keep52 13 (by decide) (by decide)).trans R51_13
  have R52_14 : get s52 14 = 100 := (keep52 14 (by decide) (by decide)).trans R51_14
  refine register ha H52 (by decide) 13 (by decide) (by decide) (((bidRest1 m a) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 13 13 32) s52 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s52 13 (get s52 13 <<< (32 : Nat))).advancePC = _
    rw [R52_13] <;> rfl
  intro s53 H53 mem53 R53_13 ps53 keep53
  have M53 : s53.mem.read8 = m := by rw [mem53];exact M52
  have R53_3 : get s53 3 = (bidDigit1 m a) := (keep53 3 (by decide) (by decide)).trans R52_3
  have R53_4 : get s53 4 = (bidDigit2 m a) := (keep53 4 (by decide) (by decide)).trans R52_4
  have R53_5 : get s53 5 = (bidDigit3 m a) := (keep53 5 (by decide) (by decide)).trans R52_5
  have R53_9 : get s53 9 = (highHalf (word m a 0)) := (keep53 9 (by decide) (by decide)).trans R52_9
  have R53_10 : get s53 10 = (word m a 0) := (keep53 10 (by decide) (by decide)).trans R52_10
  have R53_14 : get s53 14 = 100 := (keep53 14 (by decide) (by decide)).trans R52_14
  refine register ha H53 (by decide) 9 (by decide) (by decide) ((upper (word m a 0) (bidRest1 m a))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 13)) s53 = _
    rw [addRegStep]
    change (put s53 9 (get s53 9 + get s53 13)).advancePC = _
    rw [R53_9,R53_13] <;> rfl
  intro s54 H54 mem54 R54_9 ps54 keep54
  have M54 : s54.mem.read8 = m := by rw [mem54];exact M53
  have R54_3 : get s54 3 = (bidDigit1 m a) := (keep54 3 (by decide) (by decide)).trans R53_3
  have R54_4 : get s54 4 = (bidDigit2 m a) := (keep54 4 (by decide) (by decide)).trans R53_4
  have R54_5 : get s54 5 = (bidDigit3 m a) := (keep54 5 (by decide) (by decide)).trans R53_5
  have R54_10 : get s54 10 = (word m a 0) := (keep54 10 (by decide) (by decide)).trans R53_10
  have R54_14 : get s54 14 = 100 := (keep54 14 (by decide) (by decide)).trans R53_14
  refine register ha H54 (by decide) 11 (by decide) (by decide) ((halfQ (upper (word m a 0) (bidRest1 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc2 .W64 .UDIV (r 11) (r 9) (r 14)) s54 = _
    change (put s54 11 (if get s54 14 == 0#64 then 0#64 else get s54 9 / get s54 14)).advancePC = _
    rw [R54_9,R54_14] <;> rfl
  intro s55 H55 mem55 R55_11 ps55 keep55
  have M55 : s55.mem.read8 = m := by rw [mem55];exact M54
  have R55_3 : get s55 3 = (bidDigit1 m a) := (keep55 3 (by decide) (by decide)).trans R54_3
  have R55_4 : get s55 4 = (bidDigit2 m a) := (keep55 4 (by decide) (by decide)).trans R54_4
  have R55_5 : get s55 5 = (bidDigit3 m a) := (keep55 5 (by decide) (by decide)).trans R54_5
  have R55_9 : get s55 9 = (upper (word m a 0) (bidRest1 m a)) := (keep55 9 (by decide) (by decide)).trans R54_9
  have R55_10 : get s55 10 = (word m a 0) := (keep55 10 (by decide) (by decide)).trans R54_10
  have R55_14 : get s55 14 = 100 := (keep55 14 (by decide) (by decide)).trans R54_14
  refine register ha H55 (by decide) 13 (by decide) (by decide) ((halfQ (upper (word m a 0) (bidRest1 m a)) * 100)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 13) (r 11) (r 14) .xzr) s55 = _
    rw [mulStep]
    change (put s55 13 (get s55 11 * get s55 14)).advancePC = _
    rw [R55_11,R55_14] <;> rfl
  intro s56 H56 mem56 R56_13 ps56 keep56
  have M56 : s56.mem.read8 = m := by rw [mem56];exact M55
  have R56_3 : get s56 3 = (bidDigit1 m a) := (keep56 3 (by decide) (by decide)).trans R55_3
  have R56_4 : get s56 4 = (bidDigit2 m a) := (keep56 4 (by decide) (by decide)).trans R55_4
  have R56_5 : get s56 5 = (bidDigit3 m a) := (keep56 5 (by decide) (by decide)).trans R55_5
  have R56_9 : get s56 9 = (upper (word m a 0) (bidRest1 m a)) := (keep56 9 (by decide) (by decide)).trans R55_9
  have R56_10 : get s56 10 = (word m a 0) := (keep56 10 (by decide) (by decide)).trans R55_10
  have R56_11 : get s56 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep56 11 (by decide) (by decide)).trans R55_11
  have R56_14 : get s56 14 = 100 := (keep56 14 (by decide) (by decide)).trans R55_14
  refine register ha H56 (by decide) 13 (by decide) (by decide) ((halfR (upper (word m a 0) (bidRest1 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 13) (r 9) (r 13)) s56 = _
    rw [subRegStep]
    change (put s56 13 (get s56 9 - get s56 13)).advancePC = _
    rw [R56_9,R56_13] <;> rfl
  intro s57 H57 mem57 R57_13 ps57 keep57
  have M57 : s57.mem.read8 = m := by rw [mem57];exact M56
  have R57_3 : get s57 3 = (bidDigit1 m a) := (keep57 3 (by decide) (by decide)).trans R56_3
  have R57_4 : get s57 4 = (bidDigit2 m a) := (keep57 4 (by decide) (by decide)).trans R56_4
  have R57_5 : get s57 5 = (bidDigit3 m a) := (keep57 5 (by decide) (by decide)).trans R56_5
  have R57_10 : get s57 10 = (word m a 0) := (keep57 10 (by decide) (by decide)).trans R56_10
  have R57_11 : get s57 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep57 11 (by decide) (by decide)).trans R56_11
  have R57_14 : get s57 14 = 100 := (keep57 14 (by decide) (by decide)).trans R56_14
  refine register ha H57 (by decide) 9 (by decide) (by decide) (((word m a 0) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 9 10 32) s57 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s57 9 (get s57 10 <<< (32 : Nat))).advancePC = _
    rw [R57_10] <;> rfl
  intro s58 H58 mem58 R58_9 ps58 keep58
  have M58 : s58.mem.read8 = m := by rw [mem58];exact M57
  have R58_3 : get s58 3 = (bidDigit1 m a) := (keep58 3 (by decide) (by decide)).trans R57_3
  have R58_4 : get s58 4 = (bidDigit2 m a) := (keep58 4 (by decide) (by decide)).trans R57_4
  have R58_5 : get s58 5 = (bidDigit3 m a) := (keep58 5 (by decide) (by decide)).trans R57_5
  have R58_11 : get s58 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep58 11 (by decide) (by decide)).trans R57_11
  have R58_13 : get s58 13 = (halfR (upper (word m a 0) (bidRest1 m a))) := (keep58 13 (by decide) (by decide)).trans R57_13
  have R58_14 : get s58 14 = 100 := (keep58 14 (by decide) (by decide)).trans R57_14
  refine register ha H58 (by decide) 9 (by decide) (by decide) ((lowHalf (word m a 0))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 9 32) s58 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s58 9 (get s58 9 >>> (32 : Nat))).advancePC = _
    rw [R58_9] <;> rfl
  intro s59 H59 mem59 R59_9 ps59 keep59
  have M59 : s59.mem.read8 = m := by rw [mem59];exact M58
  have R59_3 : get s59 3 = (bidDigit1 m a) := (keep59 3 (by decide) (by decide)).trans R58_3
  have R59_4 : get s59 4 = (bidDigit2 m a) := (keep59 4 (by decide) (by decide)).trans R58_4
  have R59_5 : get s59 5 = (bidDigit3 m a) := (keep59 5 (by decide) (by decide)).trans R58_5
  have R59_11 : get s59 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep59 11 (by decide) (by decide)).trans R58_11
  have R59_13 : get s59 13 = (halfR (upper (word m a 0) (bidRest1 m a))) := (keep59 13 (by decide) (by decide)).trans R58_13
  have R59_14 : get s59 14 = 100 := (keep59 14 (by decide) (by decide)).trans R58_14
  refine register ha H59 (by decide) 13 (by decide) (by decide) ((halfR (upper (word m a 0) (bidRest1 m a)) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H59.pc,H59.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 13 13 32) s59 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s59 13 (get s59 13 <<< (32 : Nat))).advancePC = _
    rw [R59_13] <;> rfl
  intro s60 H60 mem60 R60_13 ps60 keep60
  have M60 : s60.mem.read8 = m := by rw [mem60];exact M59
  have R60_3 : get s60 3 = (bidDigit1 m a) := (keep60 3 (by decide) (by decide)).trans R59_3
  have R60_4 : get s60 4 = (bidDigit2 m a) := (keep60 4 (by decide) (by decide)).trans R59_4
  have R60_5 : get s60 5 = (bidDigit3 m a) := (keep60 5 (by decide) (by decide)).trans R59_5
  have R60_9 : get s60 9 = (lowHalf (word m a 0)) := (keep60 9 (by decide) (by decide)).trans R59_9
  have R60_11 : get s60 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep60 11 (by decide) (by decide)).trans R59_11
  have R60_14 : get s60 14 = 100 := (keep60 14 (by decide) (by decide)).trans R59_14
  refine register ha H60 (by decide) 9 (by decide) (by decide) ((lower (word m a 0) (bidRest1 m a))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 13)) s60 = _
    rw [addRegStep]
    change (put s60 9 (get s60 9 + get s60 13)).advancePC = _
    rw [R60_9,R60_13] <;> rfl
  intro s61 H61 mem61 R61_9 ps61 keep61
  have M61 : s61.mem.read8 = m := by rw [mem61];exact M60
  have R61_3 : get s61 3 = (bidDigit1 m a) := (keep61 3 (by decide) (by decide)).trans R60_3
  have R61_4 : get s61 4 = (bidDigit2 m a) := (keep61 4 (by decide) (by decide)).trans R60_4
  have R61_5 : get s61 5 = (bidDigit3 m a) := (keep61 5 (by decide) (by decide)).trans R60_5
  have R61_11 : get s61 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep61 11 (by decide) (by decide)).trans R60_11
  have R61_14 : get s61 14 = 100 := (keep61 14 (by decide) (by decide)).trans R60_14
  refine register ha H61 (by decide) 12 (by decide) (by decide) ((halfQ (lower (word m a 0) (bidRest1 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H61.pc,H61.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc2 .W64 .UDIV (r 12) (r 9) (r 14)) s61 = _
    change (put s61 12 (if get s61 14 == 0#64 then 0#64 else get s61 9 / get s61 14)).advancePC = _
    rw [R61_9,R61_14] <;> rfl
  intro s62 H62 mem62 R62_12 ps62 keep62
  have M62 : s62.mem.read8 = m := by rw [mem62];exact M61
  have R62_3 : get s62 3 = (bidDigit1 m a) := (keep62 3 (by decide) (by decide)).trans R61_3
  have R62_4 : get s62 4 = (bidDigit2 m a) := (keep62 4 (by decide) (by decide)).trans R61_4
  have R62_5 : get s62 5 = (bidDigit3 m a) := (keep62 5 (by decide) (by decide)).trans R61_5
  have R62_9 : get s62 9 = (lower (word m a 0) (bidRest1 m a)) := (keep62 9 (by decide) (by decide)).trans R61_9
  have R62_11 : get s62 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep62 11 (by decide) (by decide)).trans R61_11
  have R62_14 : get s62 14 = 100 := (keep62 14 (by decide) (by decide)).trans R61_14
  refine register ha H62 (by decide) 13 (by decide) (by decide) ((halfQ (lower (word m a 0) (bidRest1 m a)) * 100)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 13) (r 12) (r 14) .xzr) s62 = _
    rw [mulStep]
    change (put s62 13 (get s62 12 * get s62 14)).advancePC = _
    rw [R62_12,R62_14] <;> rfl
  intro s63 H63 mem63 R63_13 ps63 keep63
  have M63 : s63.mem.read8 = m := by rw [mem63];exact M62
  have R63_3 : get s63 3 = (bidDigit1 m a) := (keep63 3 (by decide) (by decide)).trans R62_3
  have R63_4 : get s63 4 = (bidDigit2 m a) := (keep63 4 (by decide) (by decide)).trans R62_4
  have R63_5 : get s63 5 = (bidDigit3 m a) := (keep63 5 (by decide) (by decide)).trans R62_5
  have R63_9 : get s63 9 = (lower (word m a 0) (bidRest1 m a)) := (keep63 9 (by decide) (by decide)).trans R62_9
  have R63_11 : get s63 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep63 11 (by decide) (by decide)).trans R62_11
  have R63_12 : get s63 12 = (halfQ (lower (word m a 0) (bidRest1 m a))) := (keep63 12 (by decide) (by decide)).trans R62_12
  refine register ha H63 (by decide) 13 (by decide) (by decide) ((bidRest0 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H63.pc,H63.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 13) (r 9) (r 13)) s63 = _
    rw [subRegStep]
    change (put s63 13 (get s63 9 - get s63 13)).advancePC = _
    rw [R63_9,R63_13]
    exact congrArg (fun z => (put s63 13 z).advancePC) (longDivision (word m a 0) (bidRest1 m a) (remLt ..)).2
  intro s64 H64 mem64 R64_13 ps64 keep64
  have M64 : s64.mem.read8 = m := by rw [mem64];exact M63
  have R64_3 : get s64 3 = (bidDigit1 m a) := (keep64 3 (by decide) (by decide)).trans R63_3
  have R64_4 : get s64 4 = (bidDigit2 m a) := (keep64 4 (by decide) (by decide)).trans R63_4
  have R64_5 : get s64 5 = (bidDigit3 m a) := (keep64 5 (by decide) (by decide)).trans R63_5
  have R64_11 : get s64 11 = (halfQ (upper (word m a 0) (bidRest1 m a))) := (keep64 11 (by decide) (by decide)).trans R63_11
  have R64_12 : get s64 12 = (halfQ (lower (word m a 0) (bidRest1 m a))) := (keep64 12 (by decide) (by decide)).trans R63_12
  refine register ha H64 (by decide) 11 (by decide) (by decide) ((halfQ (upper (word m a 0) (bidRest1 m a)) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 11 11 32) s64 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s64 11 (get s64 11 <<< (32 : Nat))).advancePC = _
    rw [R64_11] <;> rfl
  intro s65 H65 mem65 R65_11 ps65 keep65
  have M65 : s65.mem.read8 = m := by rw [mem65];exact M64
  have R65_3 : get s65 3 = (bidDigit1 m a) := (keep65 3 (by decide) (by decide)).trans R64_3
  have R65_4 : get s65 4 = (bidDigit2 m a) := (keep65 4 (by decide) (by decide)).trans R64_4
  have R65_5 : get s65 5 = (bidDigit3 m a) := (keep65 5 (by decide) (by decide)).trans R64_5
  have R65_12 : get s65 12 = (halfQ (lower (word m a 0) (bidRest1 m a))) := (keep65 12 (by decide) (by decide)).trans R64_12
  refine register ha H65 (by decide) 2 (by decide) (by decide) ((bidDigit0 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H65.pc,H65.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 2) (r 12) (r 11)) s65 = _
    rw [addRegStep]
    change (put s65 2 (get s65 12 + get s65 11)).advancePC = _
    rw [R65_11,R65_12]
    exact congrArg (fun z => (put s65 2 z).advancePC) (longDivision (word m a 0) (bidRest1 m a) (remLt ..)).1
  intro s66 H66 mem66 R66_2 ps66 keep66
  have M66 : s66.mem.read8 = m := by rw [mem66];exact M65
  have R66_3 : get s66 3 = (bidDigit1 m a) := (keep66 3 (by decide) (by decide)).trans R65_3
  have R66_4 : get s66 4 = (bidDigit2 m a) := (keep66 4 (by decide) (by decide)).trans R65_4
  have R66_5 : get s66 5 = (bidDigit3 m a) := (keep66 5 (by decide) (by decide)).trans R65_5
  exact part66 ha he H66 M66 R66_2 R66_3 R66_4 R66_5

private theorem part34 (ha : admitted e m a) (he : Entry m a)
    {s34 : State} (H34 : Ready e m a 0 34 s34) (M34 : s34.mem.read8 = m)
    (R34_4 : get s34 4 = (bidDigit2 m a))
    (R34_5 : get s34 5 = (bidDigit3 m a))
    (R34_13 : get s34 13 = (bidRest2 m a))
    (R34_14 : get s34 14 = 100)
    : Runs e m a s34
      ([rd e 34 (a.view+8) 8, quiet e 35, quiet e 36, quiet e 37, quiet e 38,
    quiet e 39, quiet e 40, quiet e 41, quiet e 42, quiet e 43,
    quiet e 44, quiet e 45, quiet e 46, quiet e 47, quiet e 48,
    quiet e 49, rd e 50 (a.view+0) 8, quiet e 51, quiet e 52, quiet e 53,
    quiet e 54, quiet e 55, quiet e 56, quiet e 57, quiet e 58,
    quiet e 59, quiet e 60, quiet e 61, quiet e 62, quiet e 63,
    quiet e 64, quiet e 65, rd e 66 (a.view+64) 8, quiet e 67, quiet e 68,
    quiet e 69, quiet e 70, quiet e 71, quiet e 72, quiet e 73,
    quiet e 74, quiet e 75, quiet e 76, quiet e 77, quiet e 78,
    quiet e 79, quiet e 80, quiet e 81, quiet e 82, quiet e 83,
    quiet e 84, quiet e 85, quiet e 86, rd e 87 (a.view+32) 8, quiet e 88,
    rd e 89 (a.view+40) 8, quiet e 90, rd e 91 (a.view+48) 8, quiet e 92, rd e 93 (a.view+56) 8,
    quiet e 94, quiet e 95, quiet e 96, wr e 97 a.out, quiet e 98,
    quiet e 99]) := by
  have ptr34 : get s34 0 + 8 = addr (a.view+8) := by
    rw [show get s34 0 = addr a.view from H34.arg ha 0 (by decide),show (8 : Limb) = addr 8 from rfl,← BitVec.ofNat_add]
  have read34 := H34.readWord (show Fits (a.view+8) 8 from he.input (by decide : 1 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H34 (by decide) 10 (by decide) (by decide) ((word m a 8)) rfl rfl ?_
    [⟨false,addr (a.view+8),8⟩] (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr34,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 8) s34 = _
    rw [loadField _ _ _ _ _ (by rw [ptr34];exact read34.1),ptr34,read34.2,M34] <;> rfl
  intro s35 H35 mem35 R35_10 ps35 keep35
  have M35 : s35.mem.read8 = m := by rw [mem35];exact M34
  have R35_4 : get s35 4 = (bidDigit2 m a) := (keep35 4 (by decide) (by decide)).trans R34_4
  have R35_5 : get s35 5 = (bidDigit3 m a) := (keep35 5 (by decide) (by decide)).trans R34_5
  have R35_13 : get s35 13 = (bidRest2 m a) := (keep35 13 (by decide) (by decide)).trans R34_13
  have R35_14 : get s35 14 = 100 := (keep35 14 (by decide) (by decide)).trans R34_14
  refine register ha H35 (by decide) 9 (by decide) (by decide) ((highHalf (word m a 8))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 10 32) s35 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s35 9 (get s35 10 >>> (32 : Nat))).advancePC = _
    rw [R35_10] <;> rfl
  intro s36 H36 mem36 R36_9 ps36 keep36
  have M36 : s36.mem.read8 = m := by rw [mem36];exact M35
  have R36_4 : get s36 4 = (bidDigit2 m a) := (keep36 4 (by decide) (by decide)).trans R35_4
  have R36_5 : get s36 5 = (bidDigit3 m a) := (keep36 5 (by decide) (by decide)).trans R35_5
  have R36_10 : get s36 10 = (word m a 8) := (keep36 10 (by decide) (by decide)).trans R35_10
  have R36_13 : get s36 13 = (bidRest2 m a) := (keep36 13 (by decide) (by decide)).trans R35_13
  have R36_14 : get s36 14 = 100 := (keep36 14 (by decide) (by decide)).trans R35_14
  refine register ha H36 (by decide) 13 (by decide) (by decide) (((bidRest2 m a) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 13 13 32) s36 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s36 13 (get s36 13 <<< (32 : Nat))).advancePC = _
    rw [R36_13] <;> rfl
  intro s37 H37 mem37 R37_13 ps37 keep37
  have M37 : s37.mem.read8 = m := by rw [mem37];exact M36
  have R37_4 : get s37 4 = (bidDigit2 m a) := (keep37 4 (by decide) (by decide)).trans R36_4
  have R37_5 : get s37 5 = (bidDigit3 m a) := (keep37 5 (by decide) (by decide)).trans R36_5
  have R37_9 : get s37 9 = (highHalf (word m a 8)) := (keep37 9 (by decide) (by decide)).trans R36_9
  have R37_10 : get s37 10 = (word m a 8) := (keep37 10 (by decide) (by decide)).trans R36_10
  have R37_14 : get s37 14 = 100 := (keep37 14 (by decide) (by decide)).trans R36_14
  refine register ha H37 (by decide) 9 (by decide) (by decide) ((upper (word m a 8) (bidRest2 m a))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 13)) s37 = _
    rw [addRegStep]
    change (put s37 9 (get s37 9 + get s37 13)).advancePC = _
    rw [R37_9,R37_13] <;> rfl
  intro s38 H38 mem38 R38_9 ps38 keep38
  have M38 : s38.mem.read8 = m := by rw [mem38];exact M37
  have R38_4 : get s38 4 = (bidDigit2 m a) := (keep38 4 (by decide) (by decide)).trans R37_4
  have R38_5 : get s38 5 = (bidDigit3 m a) := (keep38 5 (by decide) (by decide)).trans R37_5
  have R38_10 : get s38 10 = (word m a 8) := (keep38 10 (by decide) (by decide)).trans R37_10
  have R38_14 : get s38 14 = 100 := (keep38 14 (by decide) (by decide)).trans R37_14
  refine register ha H38 (by decide) 11 (by decide) (by decide) ((halfQ (upper (word m a 8) (bidRest2 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H38.pc,H38.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc2 .W64 .UDIV (r 11) (r 9) (r 14)) s38 = _
    change (put s38 11 (if get s38 14 == 0#64 then 0#64 else get s38 9 / get s38 14)).advancePC = _
    rw [R38_9,R38_14] <;> rfl
  intro s39 H39 mem39 R39_11 ps39 keep39
  have M39 : s39.mem.read8 = m := by rw [mem39];exact M38
  have R39_4 : get s39 4 = (bidDigit2 m a) := (keep39 4 (by decide) (by decide)).trans R38_4
  have R39_5 : get s39 5 = (bidDigit3 m a) := (keep39 5 (by decide) (by decide)).trans R38_5
  have R39_9 : get s39 9 = (upper (word m a 8) (bidRest2 m a)) := (keep39 9 (by decide) (by decide)).trans R38_9
  have R39_10 : get s39 10 = (word m a 8) := (keep39 10 (by decide) (by decide)).trans R38_10
  have R39_14 : get s39 14 = 100 := (keep39 14 (by decide) (by decide)).trans R38_14
  refine register ha H39 (by decide) 13 (by decide) (by decide) ((halfQ (upper (word m a 8) (bidRest2 m a)) * 100)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 13) (r 11) (r 14) .xzr) s39 = _
    rw [mulStep]
    change (put s39 13 (get s39 11 * get s39 14)).advancePC = _
    rw [R39_11,R39_14] <;> rfl
  intro s40 H40 mem40 R40_13 ps40 keep40
  have M40 : s40.mem.read8 = m := by rw [mem40];exact M39
  have R40_4 : get s40 4 = (bidDigit2 m a) := (keep40 4 (by decide) (by decide)).trans R39_4
  have R40_5 : get s40 5 = (bidDigit3 m a) := (keep40 5 (by decide) (by decide)).trans R39_5
  have R40_9 : get s40 9 = (upper (word m a 8) (bidRest2 m a)) := (keep40 9 (by decide) (by decide)).trans R39_9
  have R40_10 : get s40 10 = (word m a 8) := (keep40 10 (by decide) (by decide)).trans R39_10
  have R40_11 : get s40 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep40 11 (by decide) (by decide)).trans R39_11
  have R40_14 : get s40 14 = 100 := (keep40 14 (by decide) (by decide)).trans R39_14
  refine register ha H40 (by decide) 13 (by decide) (by decide) ((halfR (upper (word m a 8) (bidRest2 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 13) (r 9) (r 13)) s40 = _
    rw [subRegStep]
    change (put s40 13 (get s40 9 - get s40 13)).advancePC = _
    rw [R40_9,R40_13] <;> rfl
  intro s41 H41 mem41 R41_13 ps41 keep41
  have M41 : s41.mem.read8 = m := by rw [mem41];exact M40
  have R41_4 : get s41 4 = (bidDigit2 m a) := (keep41 4 (by decide) (by decide)).trans R40_4
  have R41_5 : get s41 5 = (bidDigit3 m a) := (keep41 5 (by decide) (by decide)).trans R40_5
  have R41_10 : get s41 10 = (word m a 8) := (keep41 10 (by decide) (by decide)).trans R40_10
  have R41_11 : get s41 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep41 11 (by decide) (by decide)).trans R40_11
  have R41_14 : get s41 14 = 100 := (keep41 14 (by decide) (by decide)).trans R40_14
  refine register ha H41 (by decide) 9 (by decide) (by decide) (((word m a 8) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 9 10 32) s41 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s41 9 (get s41 10 <<< (32 : Nat))).advancePC = _
    rw [R41_10] <;> rfl
  intro s42 H42 mem42 R42_9 ps42 keep42
  have M42 : s42.mem.read8 = m := by rw [mem42];exact M41
  have R42_4 : get s42 4 = (bidDigit2 m a) := (keep42 4 (by decide) (by decide)).trans R41_4
  have R42_5 : get s42 5 = (bidDigit3 m a) := (keep42 5 (by decide) (by decide)).trans R41_5
  have R42_11 : get s42 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep42 11 (by decide) (by decide)).trans R41_11
  have R42_13 : get s42 13 = (halfR (upper (word m a 8) (bidRest2 m a))) := (keep42 13 (by decide) (by decide)).trans R41_13
  have R42_14 : get s42 14 = 100 := (keep42 14 (by decide) (by decide)).trans R41_14
  refine register ha H42 (by decide) 9 (by decide) (by decide) ((lowHalf (word m a 8))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 9 32) s42 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s42 9 (get s42 9 >>> (32 : Nat))).advancePC = _
    rw [R42_9] <;> rfl
  intro s43 H43 mem43 R43_9 ps43 keep43
  have M43 : s43.mem.read8 = m := by rw [mem43];exact M42
  have R43_4 : get s43 4 = (bidDigit2 m a) := (keep43 4 (by decide) (by decide)).trans R42_4
  have R43_5 : get s43 5 = (bidDigit3 m a) := (keep43 5 (by decide) (by decide)).trans R42_5
  have R43_11 : get s43 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep43 11 (by decide) (by decide)).trans R42_11
  have R43_13 : get s43 13 = (halfR (upper (word m a 8) (bidRest2 m a))) := (keep43 13 (by decide) (by decide)).trans R42_13
  have R43_14 : get s43 14 = 100 := (keep43 14 (by decide) (by decide)).trans R42_14
  refine register ha H43 (by decide) 13 (by decide) (by decide) ((halfR (upper (word m a 8) (bidRest2 m a)) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 13 13 32) s43 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s43 13 (get s43 13 <<< (32 : Nat))).advancePC = _
    rw [R43_13] <;> rfl
  intro s44 H44 mem44 R44_13 ps44 keep44
  have M44 : s44.mem.read8 = m := by rw [mem44];exact M43
  have R44_4 : get s44 4 = (bidDigit2 m a) := (keep44 4 (by decide) (by decide)).trans R43_4
  have R44_5 : get s44 5 = (bidDigit3 m a) := (keep44 5 (by decide) (by decide)).trans R43_5
  have R44_9 : get s44 9 = (lowHalf (word m a 8)) := (keep44 9 (by decide) (by decide)).trans R43_9
  have R44_11 : get s44 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep44 11 (by decide) (by decide)).trans R43_11
  have R44_14 : get s44 14 = 100 := (keep44 14 (by decide) (by decide)).trans R43_14
  refine register ha H44 (by decide) 9 (by decide) (by decide) ((lower (word m a 8) (bidRest2 m a))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 13)) s44 = _
    rw [addRegStep]
    change (put s44 9 (get s44 9 + get s44 13)).advancePC = _
    rw [R44_9,R44_13] <;> rfl
  intro s45 H45 mem45 R45_9 ps45 keep45
  have M45 : s45.mem.read8 = m := by rw [mem45];exact M44
  have R45_4 : get s45 4 = (bidDigit2 m a) := (keep45 4 (by decide) (by decide)).trans R44_4
  have R45_5 : get s45 5 = (bidDigit3 m a) := (keep45 5 (by decide) (by decide)).trans R44_5
  have R45_11 : get s45 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep45 11 (by decide) (by decide)).trans R44_11
  have R45_14 : get s45 14 = 100 := (keep45 14 (by decide) (by decide)).trans R44_14
  refine register ha H45 (by decide) 12 (by decide) (by decide) ((halfQ (lower (word m a 8) (bidRest2 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc2 .W64 .UDIV (r 12) (r 9) (r 14)) s45 = _
    change (put s45 12 (if get s45 14 == 0#64 then 0#64 else get s45 9 / get s45 14)).advancePC = _
    rw [R45_9,R45_14] <;> rfl
  intro s46 H46 mem46 R46_12 ps46 keep46
  have M46 : s46.mem.read8 = m := by rw [mem46];exact M45
  have R46_4 : get s46 4 = (bidDigit2 m a) := (keep46 4 (by decide) (by decide)).trans R45_4
  have R46_5 : get s46 5 = (bidDigit3 m a) := (keep46 5 (by decide) (by decide)).trans R45_5
  have R46_9 : get s46 9 = (lower (word m a 8) (bidRest2 m a)) := (keep46 9 (by decide) (by decide)).trans R45_9
  have R46_11 : get s46 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep46 11 (by decide) (by decide)).trans R45_11
  have R46_14 : get s46 14 = 100 := (keep46 14 (by decide) (by decide)).trans R45_14
  refine register ha H46 (by decide) 13 (by decide) (by decide) ((halfQ (lower (word m a 8) (bidRest2 m a)) * 100)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 13) (r 12) (r 14) .xzr) s46 = _
    rw [mulStep]
    change (put s46 13 (get s46 12 * get s46 14)).advancePC = _
    rw [R46_12,R46_14] <;> rfl
  intro s47 H47 mem47 R47_13 ps47 keep47
  have M47 : s47.mem.read8 = m := by rw [mem47];exact M46
  have R47_4 : get s47 4 = (bidDigit2 m a) := (keep47 4 (by decide) (by decide)).trans R46_4
  have R47_5 : get s47 5 = (bidDigit3 m a) := (keep47 5 (by decide) (by decide)).trans R46_5
  have R47_9 : get s47 9 = (lower (word m a 8) (bidRest2 m a)) := (keep47 9 (by decide) (by decide)).trans R46_9
  have R47_11 : get s47 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep47 11 (by decide) (by decide)).trans R46_11
  have R47_12 : get s47 12 = (halfQ (lower (word m a 8) (bidRest2 m a))) := (keep47 12 (by decide) (by decide)).trans R46_12
  have R47_14 : get s47 14 = 100 := (keep47 14 (by decide) (by decide)).trans R46_14
  refine register ha H47 (by decide) 13 (by decide) (by decide) ((bidRest1 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 13) (r 9) (r 13)) s47 = _
    rw [subRegStep]
    change (put s47 13 (get s47 9 - get s47 13)).advancePC = _
    rw [R47_9,R47_13]
    exact congrArg (fun z => (put s47 13 z).advancePC) (longDivision (word m a 8) (bidRest2 m a) (remLt ..)).2
  intro s48 H48 mem48 R48_13 ps48 keep48
  have M48 : s48.mem.read8 = m := by rw [mem48];exact M47
  have R48_4 : get s48 4 = (bidDigit2 m a) := (keep48 4 (by decide) (by decide)).trans R47_4
  have R48_5 : get s48 5 = (bidDigit3 m a) := (keep48 5 (by decide) (by decide)).trans R47_5
  have R48_11 : get s48 11 = (halfQ (upper (word m a 8) (bidRest2 m a))) := (keep48 11 (by decide) (by decide)).trans R47_11
  have R48_12 : get s48 12 = (halfQ (lower (word m a 8) (bidRest2 m a))) := (keep48 12 (by decide) (by decide)).trans R47_12
  have R48_14 : get s48 14 = 100 := (keep48 14 (by decide) (by decide)).trans R47_14
  refine register ha H48 (by decide) 11 (by decide) (by decide) ((halfQ (upper (word m a 8) (bidRest2 m a)) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 11 11 32) s48 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s48 11 (get s48 11 <<< (32 : Nat))).advancePC = _
    rw [R48_11] <;> rfl
  intro s49 H49 mem49 R49_11 ps49 keep49
  have M49 : s49.mem.read8 = m := by rw [mem49];exact M48
  have R49_4 : get s49 4 = (bidDigit2 m a) := (keep49 4 (by decide) (by decide)).trans R48_4
  have R49_5 : get s49 5 = (bidDigit3 m a) := (keep49 5 (by decide) (by decide)).trans R48_5
  have R49_12 : get s49 12 = (halfQ (lower (word m a 8) (bidRest2 m a))) := (keep49 12 (by decide) (by decide)).trans R48_12
  have R49_13 : get s49 13 = (bidRest1 m a) := (keep49 13 (by decide) (by decide)).trans R48_13
  have R49_14 : get s49 14 = 100 := (keep49 14 (by decide) (by decide)).trans R48_14
  refine register ha H49 (by decide) 3 (by decide) (by decide) ((bidDigit1 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 3) (r 12) (r 11)) s49 = _
    rw [addRegStep]
    change (put s49 3 (get s49 12 + get s49 11)).advancePC = _
    rw [R49_11,R49_12]
    exact congrArg (fun z => (put s49 3 z).advancePC) (longDivision (word m a 8) (bidRest2 m a) (remLt ..)).1
  intro s50 H50 mem50 R50_3 ps50 keep50
  have M50 : s50.mem.read8 = m := by rw [mem50];exact M49
  have R50_4 : get s50 4 = (bidDigit2 m a) := (keep50 4 (by decide) (by decide)).trans R49_4
  have R50_5 : get s50 5 = (bidDigit3 m a) := (keep50 5 (by decide) (by decide)).trans R49_5
  have R50_13 : get s50 13 = (bidRest1 m a) := (keep50 13 (by decide) (by decide)).trans R49_13
  have R50_14 : get s50 14 = 100 := (keep50 14 (by decide) (by decide)).trans R49_14
  exact part50 ha he H50 M50 R50_3 R50_4 R50_5 R50_13 R50_14

private theorem part18 (ha : admitted e m a) (he : Entry m a)
    {s18 : State} (H18 : Ready e m a 0 18 s18) (M18 : s18.mem.read8 = m)
    (R18_5 : get s18 5 = (bidDigit3 m a))
    (R18_13 : get s18 13 = (bidRest3 m a))
    (R18_14 : get s18 14 = 100)
    : Runs e m a s18
      ([rd e 18 (a.view+16) 8, quiet e 19, quiet e 20, quiet e 21, quiet e 22,
    quiet e 23, quiet e 24, quiet e 25, quiet e 26, quiet e 27,
    quiet e 28, quiet e 29, quiet e 30, quiet e 31, quiet e 32,
    quiet e 33, rd e 34 (a.view+8) 8, quiet e 35, quiet e 36, quiet e 37,
    quiet e 38, quiet e 39, quiet e 40, quiet e 41, quiet e 42,
    quiet e 43, quiet e 44, quiet e 45, quiet e 46, quiet e 47,
    quiet e 48, quiet e 49, rd e 50 (a.view+0) 8, quiet e 51, quiet e 52,
    quiet e 53, quiet e 54, quiet e 55, quiet e 56, quiet e 57,
    quiet e 58, quiet e 59, quiet e 60, quiet e 61, quiet e 62,
    quiet e 63, quiet e 64, quiet e 65, rd e 66 (a.view+64) 8, quiet e 67,
    quiet e 68, quiet e 69, quiet e 70, quiet e 71, quiet e 72,
    quiet e 73, quiet e 74, quiet e 75, quiet e 76, quiet e 77,
    quiet e 78, quiet e 79, quiet e 80, quiet e 81, quiet e 82,
    quiet e 83, quiet e 84, quiet e 85, quiet e 86, rd e 87 (a.view+32) 8,
    quiet e 88, rd e 89 (a.view+40) 8, quiet e 90, rd e 91 (a.view+48) 8, quiet e 92,
    rd e 93 (a.view+56) 8, quiet e 94, quiet e 95, quiet e 96, wr e 97 a.out,
    quiet e 98, quiet e 99]) := by
  have ptr18 : get s18 0 + 16 = addr (a.view+16) := by
    rw [show get s18 0 = addr a.view from H18.arg ha 0 (by decide),show (16 : Limb) = addr 16 from rfl,← BitVec.ofNat_add]
  have read18 := H18.readWord (show Fits (a.view+16) 8 from he.input (by decide : 2 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H18 (by decide) 10 (by decide) (by decide) ((word m a 16)) rfl rfl ?_
    [⟨false,addr (a.view+16),8⟩] (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr18,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 16) s18 = _
    rw [loadField _ _ _ _ _ (by rw [ptr18];exact read18.1),ptr18,read18.2,M18] <;> rfl
  intro s19 H19 mem19 R19_10 ps19 keep19
  have M19 : s19.mem.read8 = m := by rw [mem19];exact M18
  have R19_5 : get s19 5 = (bidDigit3 m a) := (keep19 5 (by decide) (by decide)).trans R18_5
  have R19_13 : get s19 13 = (bidRest3 m a) := (keep19 13 (by decide) (by decide)).trans R18_13
  have R19_14 : get s19 14 = 100 := (keep19 14 (by decide) (by decide)).trans R18_14
  refine register ha H19 (by decide) 9 (by decide) (by decide) ((highHalf (word m a 16))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 10 32) s19 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s19 9 (get s19 10 >>> (32 : Nat))).advancePC = _
    rw [R19_10] <;> rfl
  intro s20 H20 mem20 R20_9 ps20 keep20
  have M20 : s20.mem.read8 = m := by rw [mem20];exact M19
  have R20_5 : get s20 5 = (bidDigit3 m a) := (keep20 5 (by decide) (by decide)).trans R19_5
  have R20_10 : get s20 10 = (word m a 16) := (keep20 10 (by decide) (by decide)).trans R19_10
  have R20_13 : get s20 13 = (bidRest3 m a) := (keep20 13 (by decide) (by decide)).trans R19_13
  have R20_14 : get s20 14 = 100 := (keep20 14 (by decide) (by decide)).trans R19_14
  refine register ha H20 (by decide) 13 (by decide) (by decide) (((bidRest3 m a) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 13 13 32) s20 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s20 13 (get s20 13 <<< (32 : Nat))).advancePC = _
    rw [R20_13] <;> rfl
  intro s21 H21 mem21 R21_13 ps21 keep21
  have M21 : s21.mem.read8 = m := by rw [mem21];exact M20
  have R21_5 : get s21 5 = (bidDigit3 m a) := (keep21 5 (by decide) (by decide)).trans R20_5
  have R21_9 : get s21 9 = (highHalf (word m a 16)) := (keep21 9 (by decide) (by decide)).trans R20_9
  have R21_10 : get s21 10 = (word m a 16) := (keep21 10 (by decide) (by decide)).trans R20_10
  have R21_14 : get s21 14 = 100 := (keep21 14 (by decide) (by decide)).trans R20_14
  refine register ha H21 (by decide) 9 (by decide) (by decide) ((upper (word m a 16) (bidRest3 m a))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 13)) s21 = _
    rw [addRegStep]
    change (put s21 9 (get s21 9 + get s21 13)).advancePC = _
    rw [R21_9,R21_13] <;> rfl
  intro s22 H22 mem22 R22_9 ps22 keep22
  have M22 : s22.mem.read8 = m := by rw [mem22];exact M21
  have R22_5 : get s22 5 = (bidDigit3 m a) := (keep22 5 (by decide) (by decide)).trans R21_5
  have R22_10 : get s22 10 = (word m a 16) := (keep22 10 (by decide) (by decide)).trans R21_10
  have R22_14 : get s22 14 = 100 := (keep22 14 (by decide) (by decide)).trans R21_14
  refine register ha H22 (by decide) 11 (by decide) (by decide) ((halfQ (upper (word m a 16) (bidRest3 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc2 .W64 .UDIV (r 11) (r 9) (r 14)) s22 = _
    change (put s22 11 (if get s22 14 == 0#64 then 0#64 else get s22 9 / get s22 14)).advancePC = _
    rw [R22_9,R22_14] <;> rfl
  intro s23 H23 mem23 R23_11 ps23 keep23
  have M23 : s23.mem.read8 = m := by rw [mem23];exact M22
  have R23_5 : get s23 5 = (bidDigit3 m a) := (keep23 5 (by decide) (by decide)).trans R22_5
  have R23_9 : get s23 9 = (upper (word m a 16) (bidRest3 m a)) := (keep23 9 (by decide) (by decide)).trans R22_9
  have R23_10 : get s23 10 = (word m a 16) := (keep23 10 (by decide) (by decide)).trans R22_10
  have R23_14 : get s23 14 = 100 := (keep23 14 (by decide) (by decide)).trans R22_14
  refine register ha H23 (by decide) 13 (by decide) (by decide) ((halfQ (upper (word m a 16) (bidRest3 m a)) * 100)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 13) (r 11) (r 14) .xzr) s23 = _
    rw [mulStep]
    change (put s23 13 (get s23 11 * get s23 14)).advancePC = _
    rw [R23_11,R23_14] <;> rfl
  intro s24 H24 mem24 R24_13 ps24 keep24
  have M24 : s24.mem.read8 = m := by rw [mem24];exact M23
  have R24_5 : get s24 5 = (bidDigit3 m a) := (keep24 5 (by decide) (by decide)).trans R23_5
  have R24_9 : get s24 9 = (upper (word m a 16) (bidRest3 m a)) := (keep24 9 (by decide) (by decide)).trans R23_9
  have R24_10 : get s24 10 = (word m a 16) := (keep24 10 (by decide) (by decide)).trans R23_10
  have R24_11 : get s24 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep24 11 (by decide) (by decide)).trans R23_11
  have R24_14 : get s24 14 = 100 := (keep24 14 (by decide) (by decide)).trans R23_14
  refine register ha H24 (by decide) 13 (by decide) (by decide) ((halfR (upper (word m a 16) (bidRest3 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 13) (r 9) (r 13)) s24 = _
    rw [subRegStep]
    change (put s24 13 (get s24 9 - get s24 13)).advancePC = _
    rw [R24_9,R24_13] <;> rfl
  intro s25 H25 mem25 R25_13 ps25 keep25
  have M25 : s25.mem.read8 = m := by rw [mem25];exact M24
  have R25_5 : get s25 5 = (bidDigit3 m a) := (keep25 5 (by decide) (by decide)).trans R24_5
  have R25_10 : get s25 10 = (word m a 16) := (keep25 10 (by decide) (by decide)).trans R24_10
  have R25_11 : get s25 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep25 11 (by decide) (by decide)).trans R24_11
  have R25_14 : get s25 14 = 100 := (keep25 14 (by decide) (by decide)).trans R24_14
  refine register ha H25 (by decide) 9 (by decide) (by decide) (((word m a 16) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 9 10 32) s25 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s25 9 (get s25 10 <<< (32 : Nat))).advancePC = _
    rw [R25_10] <;> rfl
  intro s26 H26 mem26 R26_9 ps26 keep26
  have M26 : s26.mem.read8 = m := by rw [mem26];exact M25
  have R26_5 : get s26 5 = (bidDigit3 m a) := (keep26 5 (by decide) (by decide)).trans R25_5
  have R26_11 : get s26 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep26 11 (by decide) (by decide)).trans R25_11
  have R26_13 : get s26 13 = (halfR (upper (word m a 16) (bidRest3 m a))) := (keep26 13 (by decide) (by decide)).trans R25_13
  have R26_14 : get s26 14 = 100 := (keep26 14 (by decide) (by decide)).trans R25_14
  refine register ha H26 (by decide) 9 (by decide) (by decide) ((lowHalf (word m a 16))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H26.pc,H26.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 9 32) s26 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s26 9 (get s26 9 >>> (32 : Nat))).advancePC = _
    rw [R26_9] <;> rfl
  intro s27 H27 mem27 R27_9 ps27 keep27
  have M27 : s27.mem.read8 = m := by rw [mem27];exact M26
  have R27_5 : get s27 5 = (bidDigit3 m a) := (keep27 5 (by decide) (by decide)).trans R26_5
  have R27_11 : get s27 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep27 11 (by decide) (by decide)).trans R26_11
  have R27_13 : get s27 13 = (halfR (upper (word m a 16) (bidRest3 m a))) := (keep27 13 (by decide) (by decide)).trans R26_13
  have R27_14 : get s27 14 = 100 := (keep27 14 (by decide) (by decide)).trans R26_14
  refine register ha H27 (by decide) 13 (by decide) (by decide) ((halfR (upper (word m a 16) (bidRest3 m a)) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 13 13 32) s27 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s27 13 (get s27 13 <<< (32 : Nat))).advancePC = _
    rw [R27_13] <;> rfl
  intro s28 H28 mem28 R28_13 ps28 keep28
  have M28 : s28.mem.read8 = m := by rw [mem28];exact M27
  have R28_5 : get s28 5 = (bidDigit3 m a) := (keep28 5 (by decide) (by decide)).trans R27_5
  have R28_9 : get s28 9 = (lowHalf (word m a 16)) := (keep28 9 (by decide) (by decide)).trans R27_9
  have R28_11 : get s28 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep28 11 (by decide) (by decide)).trans R27_11
  have R28_14 : get s28 14 = 100 := (keep28 14 (by decide) (by decide)).trans R27_14
  refine register ha H28 (by decide) 9 (by decide) (by decide) ((lower (word m a 16) (bidRest3 m a))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 13)) s28 = _
    rw [addRegStep]
    change (put s28 9 (get s28 9 + get s28 13)).advancePC = _
    rw [R28_9,R28_13] <;> rfl
  intro s29 H29 mem29 R29_9 ps29 keep29
  have M29 : s29.mem.read8 = m := by rw [mem29];exact M28
  have R29_5 : get s29 5 = (bidDigit3 m a) := (keep29 5 (by decide) (by decide)).trans R28_5
  have R29_11 : get s29 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep29 11 (by decide) (by decide)).trans R28_11
  have R29_14 : get s29 14 = 100 := (keep29 14 (by decide) (by decide)).trans R28_14
  refine register ha H29 (by decide) 12 (by decide) (by decide) ((halfQ (lower (word m a 16) (bidRest3 m a)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc2 .W64 .UDIV (r 12) (r 9) (r 14)) s29 = _
    change (put s29 12 (if get s29 14 == 0#64 then 0#64 else get s29 9 / get s29 14)).advancePC = _
    rw [R29_9,R29_14] <;> rfl
  intro s30 H30 mem30 R30_12 ps30 keep30
  have M30 : s30.mem.read8 = m := by rw [mem30];exact M29
  have R30_5 : get s30 5 = (bidDigit3 m a) := (keep30 5 (by decide) (by decide)).trans R29_5
  have R30_9 : get s30 9 = (lower (word m a 16) (bidRest3 m a)) := (keep30 9 (by decide) (by decide)).trans R29_9
  have R30_11 : get s30 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep30 11 (by decide) (by decide)).trans R29_11
  have R30_14 : get s30 14 = 100 := (keep30 14 (by decide) (by decide)).trans R29_14
  refine register ha H30 (by decide) 13 (by decide) (by decide) ((halfQ (lower (word m a 16) (bidRest3 m a)) * 100)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 13) (r 12) (r 14) .xzr) s30 = _
    rw [mulStep]
    change (put s30 13 (get s30 12 * get s30 14)).advancePC = _
    rw [R30_12,R30_14] <;> rfl
  intro s31 H31 mem31 R31_13 ps31 keep31
  have M31 : s31.mem.read8 = m := by rw [mem31];exact M30
  have R31_5 : get s31 5 = (bidDigit3 m a) := (keep31 5 (by decide) (by decide)).trans R30_5
  have R31_9 : get s31 9 = (lower (word m a 16) (bidRest3 m a)) := (keep31 9 (by decide) (by decide)).trans R30_9
  have R31_11 : get s31 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep31 11 (by decide) (by decide)).trans R30_11
  have R31_12 : get s31 12 = (halfQ (lower (word m a 16) (bidRest3 m a))) := (keep31 12 (by decide) (by decide)).trans R30_12
  have R31_14 : get s31 14 = 100 := (keep31 14 (by decide) (by decide)).trans R30_14
  refine register ha H31 (by decide) 13 (by decide) (by decide) ((bidRest2 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 13) (r 9) (r 13)) s31 = _
    rw [subRegStep]
    change (put s31 13 (get s31 9 - get s31 13)).advancePC = _
    rw [R31_9,R31_13]
    exact congrArg (fun z => (put s31 13 z).advancePC) (longDivision (word m a 16) (bidRest3 m a) (remLt ..)).2
  intro s32 H32 mem32 R32_13 ps32 keep32
  have M32 : s32.mem.read8 = m := by rw [mem32];exact M31
  have R32_5 : get s32 5 = (bidDigit3 m a) := (keep32 5 (by decide) (by decide)).trans R31_5
  have R32_11 : get s32 11 = (halfQ (upper (word m a 16) (bidRest3 m a))) := (keep32 11 (by decide) (by decide)).trans R31_11
  have R32_12 : get s32 12 = (halfQ (lower (word m a 16) (bidRest3 m a))) := (keep32 12 (by decide) (by decide)).trans R31_12
  have R32_14 : get s32 14 = 100 := (keep32 14 (by decide) (by decide)).trans R31_14
  refine register ha H32 (by decide) 11 (by decide) (by decide) ((halfQ (upper (word m a 16) (bidRest3 m a)) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 11 11 32) s32 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s32 11 (get s32 11 <<< (32 : Nat))).advancePC = _
    rw [R32_11] <;> rfl
  intro s33 H33 mem33 R33_11 ps33 keep33
  have M33 : s33.mem.read8 = m := by rw [mem33];exact M32
  have R33_5 : get s33 5 = (bidDigit3 m a) := (keep33 5 (by decide) (by decide)).trans R32_5
  have R33_12 : get s33 12 = (halfQ (lower (word m a 16) (bidRest3 m a))) := (keep33 12 (by decide) (by decide)).trans R32_12
  have R33_13 : get s33 13 = (bidRest2 m a) := (keep33 13 (by decide) (by decide)).trans R32_13
  have R33_14 : get s33 14 = 100 := (keep33 14 (by decide) (by decide)).trans R32_14
  refine register ha H33 (by decide) 4 (by decide) (by decide) ((bidDigit2 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 4) (r 12) (r 11)) s33 = _
    rw [addRegStep]
    change (put s33 4 (get s33 12 + get s33 11)).advancePC = _
    rw [R33_11,R33_12]
    exact congrArg (fun z => (put s33 4 z).advancePC) (longDivision (word m a 16) (bidRest3 m a) (remLt ..)).1
  intro s34 H34 mem34 R34_4 ps34 keep34
  have M34 : s34.mem.read8 = m := by rw [mem34];exact M33
  have R34_5 : get s34 5 = (bidDigit3 m a) := (keep34 5 (by decide) (by decide)).trans R33_5
  have R34_13 : get s34 13 = (bidRest2 m a) := (keep34 13 (by decide) (by decide)).trans R33_13
  have R34_14 : get s34 14 = 100 := (keep34 14 (by decide) (by decide)).trans R33_14
  exact part34 ha he H34 M34 R34_4 R34_5 R34_13 R34_14

private theorem part0 (ha : admitted e m a) (he : Entry m a)
    {s0 : State} (H0 : Ready e m a 0 0 s0) (M0 : s0.mem.read8 = m)
    : Runs e m a s0
      ([quiet e 0, quiet e 1, rd e 2 (a.view+24) 8, quiet e 3, quiet e 4,
    quiet e 5, quiet e 6, quiet e 7, quiet e 8, quiet e 9,
    quiet e 10, quiet e 11, quiet e 12, quiet e 13, quiet e 14,
    quiet e 15, quiet e 16, quiet e 17, rd e 18 (a.view+16) 8, quiet e 19,
    quiet e 20, quiet e 21, quiet e 22, quiet e 23, quiet e 24,
    quiet e 25, quiet e 26, quiet e 27, quiet e 28, quiet e 29,
    quiet e 30, quiet e 31, quiet e 32, quiet e 33, rd e 34 (a.view+8) 8,
    quiet e 35, quiet e 36, quiet e 37, quiet e 38, quiet e 39,
    quiet e 40, quiet e 41, quiet e 42, quiet e 43, quiet e 44,
    quiet e 45, quiet e 46, quiet e 47, quiet e 48, quiet e 49,
    rd e 50 (a.view+0) 8, quiet e 51, quiet e 52, quiet e 53, quiet e 54,
    quiet e 55, quiet e 56, quiet e 57, quiet e 58, quiet e 59,
    quiet e 60, quiet e 61, quiet e 62, quiet e 63, quiet e 64,
    quiet e 65, rd e 66 (a.view+64) 8, quiet e 67, quiet e 68, quiet e 69,
    quiet e 70, quiet e 71, quiet e 72, quiet e 73, quiet e 74,
    quiet e 75, quiet e 76, quiet e 77, quiet e 78, quiet e 79,
    quiet e 80, quiet e 81, quiet e 82, quiet e 83, quiet e 84,
    quiet e 85, quiet e 86, rd e 87 (a.view+32) 8, quiet e 88, rd e 89 (a.view+40) 8,
    quiet e 90, rd e 91 (a.view+48) 8, quiet e 92, rd e 93 (a.view+56) 8, quiet e 94,
    quiet e 95, quiet e 96, wr e 97 a.out, quiet e 98, quiet e 99]) := by
  refine register ha H0 (by decide) 13 (by decide) (by decide) (0) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 13 0) s0 = _
    rfl
  intro s1 H1 mem1 R1_13 ps1 keep1
  have M1 : s1.mem.read8 = m := by rw [mem1];exact M0
  refine register ha H1 (by decide) 14 (by decide) (by decide) (100) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 14 100) s1 = _
    rfl
  intro s2 H2 mem2 R2_14 ps2 keep2
  have M2 : s2.mem.read8 = m := by rw [mem2];exact M1
  have R2_13 : get s2 13 = 0 := (keep2 13 (by decide) (by decide)).trans R1_13
  have ptr2 : get s2 0 + 24 = addr (a.view+24) := by
    rw [show get s2 0 = addr a.view from H2.arg ha 0 (by decide),show (24 : Limb) = addr 24 from rfl,← BitVec.ofNat_add]
  have read2 := H2.readWord (show Fits (a.view+24) 8 from he.input (by decide : 3 < 9))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H2 (by decide) 10 (by decide) (by decide) ((word m a 24)) rfl rfl ?_
    [⟨false,addr (a.view+24),8⟩] (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr2,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 24) s2 = _
    rw [loadField _ _ _ _ _ (by rw [ptr2];exact read2.1),ptr2,read2.2,M2] <;> rfl
  intro s3 H3 mem3 R3_10 ps3 keep3
  have M3 : s3.mem.read8 = m := by rw [mem3];exact M2
  have R3_13 : get s3 13 = 0 := (keep3 13 (by decide) (by decide)).trans R2_13
  have R3_14 : get s3 14 = 100 := (keep3 14 (by decide) (by decide)).trans R2_14
  refine register ha H3 (by decide) 9 (by decide) (by decide) ((highHalf (word m a 24))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 10 32) s3 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s3 9 (get s3 10 >>> (32 : Nat))).advancePC = _
    rw [R3_10] <;> rfl
  intro s4 H4 mem4 R4_9 ps4 keep4
  have M4 : s4.mem.read8 = m := by rw [mem4];exact M3
  have R4_10 : get s4 10 = (word m a 24) := (keep4 10 (by decide) (by decide)).trans R3_10
  have R4_13 : get s4 13 = 0 := (keep4 13 (by decide) (by decide)).trans R3_13
  have R4_14 : get s4 14 = 100 := (keep4 14 (by decide) (by decide)).trans R3_14
  refine register ha H4 (by decide) 13 (by decide) (by decide) ((0 <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 13 13 32) s4 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s4 13 (get s4 13 <<< (32 : Nat))).advancePC = _
    rw [R4_13] <;> rfl
  intro s5 H5 mem5 R5_13 ps5 keep5
  have M5 : s5.mem.read8 = m := by rw [mem5];exact M4
  have R5_9 : get s5 9 = (highHalf (word m a 24)) := (keep5 9 (by decide) (by decide)).trans R4_9
  have R5_10 : get s5 10 = (word m a 24) := (keep5 10 (by decide) (by decide)).trans R4_10
  have R5_14 : get s5 14 = 100 := (keep5 14 (by decide) (by decide)).trans R4_14
  refine register ha H5 (by decide) 9 (by decide) (by decide) ((upper (word m a 24) 0)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 13)) s5 = _
    rw [addRegStep]
    change (put s5 9 (get s5 9 + get s5 13)).advancePC = _
    rw [R5_9,R5_13] <;> rfl
  intro s6 H6 mem6 R6_9 ps6 keep6
  have M6 : s6.mem.read8 = m := by rw [mem6];exact M5
  have R6_10 : get s6 10 = (word m a 24) := (keep6 10 (by decide) (by decide)).trans R5_10
  have R6_14 : get s6 14 = 100 := (keep6 14 (by decide) (by decide)).trans R5_14
  refine register ha H6 (by decide) 11 (by decide) (by decide) ((halfQ (upper (word m a 24) 0))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc2 .W64 .UDIV (r 11) (r 9) (r 14)) s6 = _
    change (put s6 11 (if get s6 14 == 0#64 then 0#64 else get s6 9 / get s6 14)).advancePC = _
    rw [R6_9,R6_14] <;> rfl
  intro s7 H7 mem7 R7_11 ps7 keep7
  have M7 : s7.mem.read8 = m := by rw [mem7];exact M6
  have R7_9 : get s7 9 = (upper (word m a 24) 0) := (keep7 9 (by decide) (by decide)).trans R6_9
  have R7_10 : get s7 10 = (word m a 24) := (keep7 10 (by decide) (by decide)).trans R6_10
  have R7_14 : get s7 14 = 100 := (keep7 14 (by decide) (by decide)).trans R6_14
  refine register ha H7 (by decide) 13 (by decide) (by decide) ((halfQ (upper (word m a 24) 0) * 100)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 13) (r 11) (r 14) .xzr) s7 = _
    rw [mulStep]
    change (put s7 13 (get s7 11 * get s7 14)).advancePC = _
    rw [R7_11,R7_14] <;> rfl
  intro s8 H8 mem8 R8_13 ps8 keep8
  have M8 : s8.mem.read8 = m := by rw [mem8];exact M7
  have R8_9 : get s8 9 = (upper (word m a 24) 0) := (keep8 9 (by decide) (by decide)).trans R7_9
  have R8_10 : get s8 10 = (word m a 24) := (keep8 10 (by decide) (by decide)).trans R7_10
  have R8_11 : get s8 11 = (halfQ (upper (word m a 24) 0)) := (keep8 11 (by decide) (by decide)).trans R7_11
  have R8_14 : get s8 14 = 100 := (keep8 14 (by decide) (by decide)).trans R7_14
  refine register ha H8 (by decide) 13 (by decide) (by decide) ((halfR (upper (word m a 24) 0))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 13) (r 9) (r 13)) s8 = _
    rw [subRegStep]
    change (put s8 13 (get s8 9 - get s8 13)).advancePC = _
    rw [R8_9,R8_13] <;> rfl
  intro s9 H9 mem9 R9_13 ps9 keep9
  have M9 : s9.mem.read8 = m := by rw [mem9];exact M8
  have R9_10 : get s9 10 = (word m a 24) := (keep9 10 (by decide) (by decide)).trans R8_10
  have R9_11 : get s9 11 = (halfQ (upper (word m a 24) 0)) := (keep9 11 (by decide) (by decide)).trans R8_11
  have R9_14 : get s9 14 = 100 := (keep9 14 (by decide) (by decide)).trans R8_14
  refine register ha H9 (by decide) 9 (by decide) (by decide) (((word m a 24) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 9 10 32) s9 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s9 9 (get s9 10 <<< (32 : Nat))).advancePC = _
    rw [R9_10] <;> rfl
  intro s10 H10 mem10 R10_9 ps10 keep10
  have M10 : s10.mem.read8 = m := by rw [mem10];exact M9
  have R10_11 : get s10 11 = (halfQ (upper (word m a 24) 0)) := (keep10 11 (by decide) (by decide)).trans R9_11
  have R10_13 : get s10 13 = (halfR (upper (word m a 24) 0)) := (keep10 13 (by decide) (by decide)).trans R9_13
  have R10_14 : get s10 14 = 100 := (keep10 14 (by decide) (by decide)).trans R9_14
  refine register ha H10 (by decide) 9 (by decide) (by decide) ((lowHalf (word m a 24))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 9 32) s10 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s10 9 (get s10 9 >>> (32 : Nat))).advancePC = _
    rw [R10_9] <;> rfl
  intro s11 H11 mem11 R11_9 ps11 keep11
  have M11 : s11.mem.read8 = m := by rw [mem11];exact M10
  have R11_11 : get s11 11 = (halfQ (upper (word m a 24) 0)) := (keep11 11 (by decide) (by decide)).trans R10_11
  have R11_13 : get s11 13 = (halfR (upper (word m a 24) 0)) := (keep11 13 (by decide) (by decide)).trans R10_13
  have R11_14 : get s11 14 = 100 := (keep11 14 (by decide) (by decide)).trans R10_14
  refine register ha H11 (by decide) 13 (by decide) (by decide) ((halfR (upper (word m a 24) 0) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 13 13 32) s11 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s11 13 (get s11 13 <<< (32 : Nat))).advancePC = _
    rw [R11_13] <;> rfl
  intro s12 H12 mem12 R12_13 ps12 keep12
  have M12 : s12.mem.read8 = m := by rw [mem12];exact M11
  have R12_9 : get s12 9 = (lowHalf (word m a 24)) := (keep12 9 (by decide) (by decide)).trans R11_9
  have R12_11 : get s12 11 = (halfQ (upper (word m a 24) 0)) := (keep12 11 (by decide) (by decide)).trans R11_11
  have R12_14 : get s12 14 = 100 := (keep12 14 (by decide) (by decide)).trans R11_14
  refine register ha H12 (by decide) 9 (by decide) (by decide) ((lower (word m a 24) 0)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 13)) s12 = _
    rw [addRegStep]
    change (put s12 9 (get s12 9 + get s12 13)).advancePC = _
    rw [R12_9,R12_13] <;> rfl
  intro s13 H13 mem13 R13_9 ps13 keep13
  have M13 : s13.mem.read8 = m := by rw [mem13];exact M12
  have R13_11 : get s13 11 = (halfQ (upper (word m a 24) 0)) := (keep13 11 (by decide) (by decide)).trans R12_11
  have R13_14 : get s13 14 = 100 := (keep13 14 (by decide) (by decide)).trans R12_14
  refine register ha H13 (by decide) 12 (by decide) (by decide) ((halfQ (lower (word m a 24) 0))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc2 .W64 .UDIV (r 12) (r 9) (r 14)) s13 = _
    change (put s13 12 (if get s13 14 == 0#64 then 0#64 else get s13 9 / get s13 14)).advancePC = _
    rw [R13_9,R13_14] <;> rfl
  intro s14 H14 mem14 R14_12 ps14 keep14
  have M14 : s14.mem.read8 = m := by rw [mem14];exact M13
  have R14_9 : get s14 9 = (lower (word m a 24) 0) := (keep14 9 (by decide) (by decide)).trans R13_9
  have R14_11 : get s14 11 = (halfQ (upper (word m a 24) 0)) := (keep14 11 (by decide) (by decide)).trans R13_11
  have R14_14 : get s14 14 = 100 := (keep14 14 (by decide) (by decide)).trans R13_14
  refine register ha H14 (by decide) 13 (by decide) (by decide) ((halfQ (lower (word m a 24) 0) * 100)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 13) (r 12) (r 14) .xzr) s14 = _
    rw [mulStep]
    change (put s14 13 (get s14 12 * get s14 14)).advancePC = _
    rw [R14_12,R14_14] <;> rfl
  intro s15 H15 mem15 R15_13 ps15 keep15
  have M15 : s15.mem.read8 = m := by rw [mem15];exact M14
  have R15_9 : get s15 9 = (lower (word m a 24) 0) := (keep15 9 (by decide) (by decide)).trans R14_9
  have R15_11 : get s15 11 = (halfQ (upper (word m a 24) 0)) := (keep15 11 (by decide) (by decide)).trans R14_11
  have R15_12 : get s15 12 = (halfQ (lower (word m a 24) 0)) := (keep15 12 (by decide) (by decide)).trans R14_12
  have R15_14 : get s15 14 = 100 := (keep15 14 (by decide) (by decide)).trans R14_14
  refine register ha H15 (by decide) 13 (by decide) (by decide) ((bidRest3 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 13) (r 9) (r 13)) s15 = _
    rw [subRegStep]
    change (put s15 13 (get s15 9 - get s15 13)).advancePC = _
    rw [R15_9,R15_13]
    exact congrArg (fun z => (put s15 13 z).advancePC) (longDivision (word m a 24) 0 (by decide)).2
  intro s16 H16 mem16 R16_13 ps16 keep16
  have M16 : s16.mem.read8 = m := by rw [mem16];exact M15
  have R16_11 : get s16 11 = (halfQ (upper (word m a 24) 0)) := (keep16 11 (by decide) (by decide)).trans R15_11
  have R16_12 : get s16 12 = (halfQ (lower (word m a 24) 0)) := (keep16 12 (by decide) (by decide)).trans R15_12
  have R16_14 : get s16 14 = 100 := (keep16 14 (by decide) (by decide)).trans R15_14
  refine register ha H16 (by decide) 11 (by decide) (by decide) ((halfQ (upper (word m a 24) 0) <<< (32 : Nat))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 11 11 32) s16 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s16 11 (get s16 11 <<< (32 : Nat))).advancePC = _
    rw [R16_11] <;> rfl
  intro s17 H17 mem17 R17_11 ps17 keep17
  have M17 : s17.mem.read8 = m := by rw [mem17];exact M16
  have R17_12 : get s17 12 = (halfQ (lower (word m a 24) 0)) := (keep17 12 (by decide) (by decide)).trans R16_12
  have R17_13 : get s17 13 = (bidRest3 m a) := (keep17 13 (by decide) (by decide)).trans R16_13
  have R17_14 : get s17 14 = 100 := (keep17 14 (by decide) (by decide)).trans R16_14
  refine register ha H17 (by decide) 5 (by decide) (by decide) ((bidDigit3 m a)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 5) (r 12) (r 11)) s17 = _
    rw [addRegStep]
    change (put s17 5 (get s17 12 + get s17 11)).advancePC = _
    rw [R17_11,R17_12]
    exact congrArg (fun z => (put s17 5 z).advancePC) (longDivision (word m a 24) 0 (by decide)).1
  intro s18 H18 mem18 R18_5 ps18 keep18
  have M18 : s18.mem.read8 = m := by rw [mem18];exact M17
  have R18_13 : get s18 13 = (bidRest3 m a) := (keep18 13 (by decide) (by decide)).trans R17_13
  have R18_14 : get s18 14 = 100 := (keep18 14 (by decide) (by decide)).trans R17_14
  exact part18 ha he H18 M18 R18_5 R18_13 R18_14

def footprint (e : Env) (a : Args) : List Event :=
  [quiet e 0, quiet e 1, rd e 2 (a.view+24) 8, quiet e 3, quiet e 4,
    quiet e 5, quiet e 6, quiet e 7, quiet e 8, quiet e 9,
    quiet e 10, quiet e 11, quiet e 12, quiet e 13, quiet e 14,
    quiet e 15, quiet e 16, quiet e 17, rd e 18 (a.view+16) 8, quiet e 19,
    quiet e 20, quiet e 21, quiet e 22, quiet e 23, quiet e 24,
    quiet e 25, quiet e 26, quiet e 27, quiet e 28, quiet e 29,
    quiet e 30, quiet e 31, quiet e 32, quiet e 33, rd e 34 (a.view+8) 8,
    quiet e 35, quiet e 36, quiet e 37, quiet e 38, quiet e 39,
    quiet e 40, quiet e 41, quiet e 42, quiet e 43, quiet e 44,
    quiet e 45, quiet e 46, quiet e 47, quiet e 48, quiet e 49,
    rd e 50 (a.view+0) 8, quiet e 51, quiet e 52, quiet e 53, quiet e 54,
    quiet e 55, quiet e 56, quiet e 57, quiet e 58, quiet e 59,
    quiet e 60, quiet e 61, quiet e 62, quiet e 63, quiet e 64,
    quiet e 65, rd e 66 (a.view+64) 8, quiet e 67, quiet e 68, quiet e 69,
    quiet e 70, quiet e 71, quiet e 72, quiet e 73, quiet e 74,
    quiet e 75, quiet e 76, quiet e 77, quiet e 78, quiet e 79,
    quiet e 80, quiet e 81, quiet e 82, quiet e 83, quiet e 84,
    quiet e 85, quiet e 86, rd e 87 (a.view+32) 8, quiet e 88, rd e 89 (a.view+40) 8,
    quiet e 90, rd e 91 (a.view+48) 8, quiet e 92, rd e 93 (a.view+56) 8, quiet e 94,
    quiet e 95, quiet e 96, wr e 97 a.out, quiet e 98, quiet e 99]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2,.inl ⟨rfl,h.memory⟩⟩



  have M0 : s0.mem.read8 = m := funext h.memory
  exact part0 ha he H0 M0

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def allowedAccesses (a : Args) : List DataAccess :=
  [⟨false,addr (a.view+24),8⟩,
   ⟨false,addr (a.view+16),8⟩,
   ⟨false,addr (a.view+8),8⟩,
   ⟨false,addr (a.view+0),8⟩,
   ⟨false,addr (a.view+64),8⟩,
   ⟨false,addr (a.view+32),8⟩,
   ⟨false,addr (a.view+40),8⟩,
   ⟨false,addr (a.view+48),8⟩,
   ⟨false,addr (a.view+56),8⟩,
   ⟨true,addr a.out,8⟩]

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

  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 24) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 16) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 8) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 0) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 64) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 32) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 40) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 48) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 56) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact (inside (off := 0) (w := true) (he.outFit) (by decide) hq)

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
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 100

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

abbrev ControlTrace := Lantern.Reference.ProduceChoice.ControlTrace (machine) controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 400 then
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
  textBytes := 400
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 400 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 400),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 400 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 400 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 400))]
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 400 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 72 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_produce_choice
