import LanternReference.NodeGossipState
import LanternModels.ARM64.lantern_node_gossip_stateImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_gossip_state

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeGossipState
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 22

abbrev words := lantern_node_gossip_state.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

def instrs : Array Instr :=
  #[readField 9 0 0, readField 11 0 8,
    .addSubImm .W64 .SUBS .xzr (r 9) 0 false,
    .condSelect .W64 .CSEL (r 11) (r 11) .xzr .EQ,
    readField 9 0 16, readField 10 0 24,
    .addSubImm .W64 .SUBS .xzr (r 9) 0 false,
    .condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ,
    .addSubImm .W64 .SUBS .xzr (r 11) 0 false,
    .condSelect .W64 .CSEL (r 11) (r 10) (r 11) .EQ,
    movZ 10 2, movZ 12 1, readField 9 0 40,
    .addSubImm .W64 .SUBS .xzr (r 9) 0 false,
    .condSelect .W64 .CSEL (r 10) (r 12) (r 10) .EQ, readField 9 0 32,
    .addSubImm .W64 .SUBS .xzr (r 9) 0 false,
    .condSelect .W64 .CSEL (r 10) .xzr (r 10) .EQ,
    publish 11 1 0, publish 10 1 8, movZ 0 0, retInst]

theorem decoded (i : Fin 22) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 88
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 22} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 88 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 88 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 22}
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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 22)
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
    (src base : Nat) (d : Nat) (filled : Filled m a n s.mem.read8) (hn : n < 2) (hi : i < 22) (fetchOp : (instrs)[i]! = publish src base (addr d))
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

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 22)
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

private theorem silent (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 22)
    {t : State} (op : Instr) (dec : (instrs)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (obs : event op s = quiet e i) : Fragment e s t (quiet e i) := by
  apply one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [dec];assumption


def footprint (e : Env) (a : Args) : List Event :=
  [rd e 0 a.view 8,rd e 1 (a.view+8) 8,quiet e 2,quiet e 3,
   rd e 4 (a.view+16) 8,rd e 5 (a.view+24) 8,quiet e 6,quiet e 7,
   quiet e 8,quiet e 9,quiet e 10,quiet e 11,
   rd e 12 (a.view+40) 8,quiet e 13,quiet e 14,rd e 15 (a.view+32) 8,
   quiet e 16,quiet e 17,wr e 18 a.out,wr e 19 (a.out+8),
   quiet e 20,quiet e 21]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2,.inl ⟨rfl,h.memory⟩⟩



  have M0 : s0.mem.read8 = m := funext h.memory
  let d0 := addr (u64At m a.view)
  have ptr0 : get s0 0 + addr 0 = addr a.view := by
    rw [show get s0 0 = addr a.view from H0.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read0 := H0.readWord (show Fits a.view 8 from he.input (by decide : 0 < 6))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H0 (by decide) 9 (by decide) (by decide) d0 rfl rfl ?_
    [⟨false,addr a.view,8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 0)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,M0] <;> rfl
  intro s1 H1 mem1 R1_9 ps1 keep1
  have M1 : s1.mem.read8 = m := by rw [mem1];exact M0
  let id0 := addr (u64At m (a.view+8))
  have ptr1 : get s1 0 + addr 8 = addr (a.view+8) := by
    rw [show get s1 0 = addr a.view from H1.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read1 := H1.readWord (show Fits (a.view+8) 8 from he.input (by decide : 1 < 6))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H1 (by decide) 11 (by decide) (by decide) id0 rfl rfl ?_
    [⟨false,addr (a.view+8),8⟩] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr1,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 0 (addr 8)) s1 = _
    rw [loadField _ _ _ _ _ (by rw [ptr1];exact read1.1),ptr1,read1.2,M1] <;> rfl
  intro s2 H2 mem2 R2_11 ps2 keep2
  have M2 : s2.mem.read8 = m := by rw [mem2];exact M1
  let s3 := (s2.setPState (AddWithCarry64 d0 (~~~0) true).2).advancePC
  have H3 : Ready e m a 0 3 s3 := H2.flags (AddWithCarry64 d0 (~~~0) true).2
  have S2 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) 0 false) s2 = s3 := by
    change (s2.setPState (AddWithCarry64 (get s2 9) (~~~0) true).2).advancePC = _
    rw [show get s2 9 = d0 from ((keep2 9 (by decide) (by decide)).trans R1_9)]
  refine thenRun (silent ha H2 (by decide) _ rfl rfl rfl S2
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)) ?_
  have C3 : ConditionHolds .EQ s3.pstate = decide (d0 = 0) := condEQ d0 0
  have M3 : s3.mem.read8 = m := M2
  let h0 : BitVec 64 := if d0 = 0 then id0 else 0
  refine register ha H3 (by decide) 11 (by decide) (by decide) h0 rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 11) (r 11) .xzr .EQ) s3 = _
    have sel : e.prog.evalInst (.condSelect .W64 .CSEL (r 11) (r 11) .xzr .EQ) s3 =
        (put s3 11 (if ConditionHolds .EQ s3.pstate then get s3 11 else 0)).advancePC := by
      by_cases hc : ConditionHolds .EQ s3.pstate = true <;>
        simp [Program.evalInst,execInstWithSvc,execCondSelect,State.writeReg,State.readReg,hc] <;> rfl
    rw [sel,C3,show get s3 11 = id0 from R2_11]
    simp only [decide_eq_true_eq,h0]
  intro s4 H4 mem4 R4_11 ps4 keep4
  have M4 : s4.mem.read8 = m := by rw [mem4];exact M3
  let d1 := addr (u64At m (a.view+16))
  have ptr4 : get s4 0 + addr 16 = addr (a.view+16) := by
    rw [show get s4 0 = addr a.view from H4.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read4 := H4.readWord (show Fits (a.view+16) 8 from he.input (by decide : 2 < 6))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H4 (by decide) 9 (by decide) (by decide) d1 rfl rfl ?_
    [⟨false,addr (a.view+16),8⟩] (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr4,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 16)) s4 = _
    rw [loadField _ _ _ _ _ (by rw [ptr4];exact read4.1),ptr4,read4.2,M4] <;> rfl
  intro s5 H5 mem5 R5_9 ps5 keep5
  have M5 : s5.mem.read8 = m := by rw [mem5];exact M4
  let id1 := addr (u64At m (a.view+24))
  have ptr5 : get s5 0 + addr 24 = addr (a.view+24) := by
    rw [show get s5 0 = addr a.view from H5.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read5 := H5.readWord (show Fits (a.view+24) 8 from he.input (by decide : 3 < 6))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H5 (by decide) 10 (by decide) (by decide) id1 rfl rfl ?_
    [⟨false,addr (a.view+24),8⟩] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr5,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 24)) s5 = _
    rw [loadField _ _ _ _ _ (by rw [ptr5];exact read5.1),ptr5,read5.2,M5] <;> rfl
  intro s6 H6 mem6 R6_10 ps6 keep6
  have M6 : s6.mem.read8 = m := by rw [mem6];exact M5
  let s7 := (s6.setPState (AddWithCarry64 d1 (~~~0) true).2).advancePC
  have H7 : Ready e m a 0 7 s7 := H6.flags (AddWithCarry64 d1 (~~~0) true).2
  have S6 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) 0 false) s6 = s7 := by
    change (s6.setPState (AddWithCarry64 (get s6 9) (~~~0) true).2).advancePC = _
    rw [show get s6 9 = d1 from ((keep6 9 (by decide) (by decide)).trans R5_9)]
  refine thenRun (silent ha H6 (by decide) _ rfl rfl rfl S6
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)) ?_
  have C7 : ConditionHolds .EQ s7.pstate = decide (d1 = 0) := condEQ d1 0
  have M7 : s7.mem.read8 = m := M6
  let h1 : BitVec 64 := if d1 = 0 then id1 else 0
  refine register ha H7 (by decide) 10 (by decide) (by decide) h1 rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ) s7 = _
    have sel : e.prog.evalInst (.condSelect .W64 .CSEL (r 10) (r 10) .xzr .EQ) s7 =
        (put s7 10 (if ConditionHolds .EQ s7.pstate then get s7 10 else 0)).advancePC := by
      by_cases hc : ConditionHolds .EQ s7.pstate = true <;>
        simp [Program.evalInst,execInstWithSvc,execCondSelect,State.writeReg,State.readReg,hc] <;> rfl
    rw [sel,C7,show get s7 10 = id1 from R6_10]
    simp only [decide_eq_true_eq,h1]
  intro s8 H8 mem8 R8_10 ps8 keep8
  have M8 : s8.mem.read8 = m := by rw [mem8];exact M7
  let s9 := (s8.setPState (AddWithCarry64 h0 (~~~0) true).2).advancePC
  have H9 : Ready e m a 0 9 s9 := H8.flags (AddWithCarry64 h0 (~~~0) true).2
  have S8 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 11) 0 false) s8 = s9 := by
    change (s8.setPState (AddWithCarry64 (get s8 11) (~~~0) true).2).advancePC = _
    rw [show get s8 11 = h0 from ((keep8 11 (by decide) (by decide)).trans ((keep6 11 (by decide) (by decide)).trans ((keep5 11 (by decide) (by decide)).trans R4_11)))]
  refine thenRun (silent ha H8 (by decide) _ rfl rfl rfl S8
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)) ?_
  have C9 : ConditionHolds .EQ s9.pstate = decide (h0 = 0) := condEQ h0 0
  have M9 : s9.mem.read8 = m := M8
  let matchId : BitVec 64 := if h0 = 0 then h1 else h0
  refine register ha H9 (by decide) 11 (by decide) (by decide) matchId rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 11) (r 10) (r 11) .EQ) s9 = _
    have sel : e.prog.evalInst (.condSelect .W64 .CSEL (r 11) (r 10) (r 11) .EQ) s9 =
        (put s9 11 (if ConditionHolds .EQ s9.pstate then get s9 10 else get s9 11)).advancePC := by
      by_cases hc : ConditionHolds .EQ s9.pstate = true <;>
        simp [Program.evalInst,execInstWithSvc,execCondSelect,State.writeReg,State.readReg,hc] <;> rfl
    rw [sel,C9,show get s9 10 = h1 from R8_10,show get s9 11 = h0 from ((keep8 11 (by decide) (by decide)).trans ((keep6 11 (by decide) (by decide)).trans ((keep5 11 (by decide) (by decide)).trans R4_11)))]
    simp only [decide_eq_true_eq,matchId]
  intro s10 H10 mem10 R10_11 ps10 keep10
  have M10 : s10.mem.read8 = m := by rw [mem10];exact M9
  refine register ha H10 (by decide) 10 (by decide) (by decide) 2 rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 10 2
  intro s11 H11 mem11 R11_10 ps11 keep11
  have M11 : s11.mem.read8 = m := by rw [mem11];exact M10
  refine register ha H11 (by decide) 12 (by decide) (by decide) 1 rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) _ ?_
  · exact movZStep _ _ 12 1
  intro s12 H12 mem12 R12_12 ps12 keep12
  have M12 : s12.mem.read8 = m := by rw [mem12];exact M11
  let uses1 := addr (u64At m (a.view+40))
  have ptr12 : get s12 0 + addr 40 = addr (a.view+40) := by
    rw [show get s12 0 = addr a.view from H12.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read12 := H12.readWord (show Fits (a.view+40) 8 from he.input (by decide : 5 < 6))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H12 (by decide) 9 (by decide) (by decide) uses1 rfl rfl ?_
    [⟨false,addr (a.view+40),8⟩] (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr12,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 40)) s12 = _
    rw [loadField _ _ _ _ _ (by rw [ptr12];exact read12.1),ptr12,read12.2,M12] <;> rfl
  intro s13 H13 mem13 R13_9 ps13 keep13
  have M13 : s13.mem.read8 = m := by rw [mem13];exact M12
  let s14 := (s13.setPState (AddWithCarry64 uses1 (~~~0) true).2).advancePC
  have H14 : Ready e m a 0 14 s14 := H13.flags (AddWithCarry64 uses1 (~~~0) true).2
  have S13 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) 0 false) s13 = s14 := by
    change (s13.setPState (AddWithCarry64 (get s13 9) (~~~0) true).2).advancePC = _
    rw [show get s13 9 = uses1 from R13_9]
  refine thenRun (silent ha H13 (by decide) _ rfl rfl rfl S13
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)) ?_
  have C14 : ConditionHolds .EQ s14.pstate = decide (uses1 = 0) := condEQ uses1 0
  have M14 : s14.mem.read8 = m := M13
  let nextIndex : BitVec 64 := if uses1 = 0 then 1 else 2
  refine register ha H14 (by decide) 10 (by decide) (by decide) nextIndex rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 10) (r 12) (r 10) .EQ) s14 = _
    have sel : e.prog.evalInst (.condSelect .W64 .CSEL (r 10) (r 12) (r 10) .EQ) s14 =
        (put s14 10 (if ConditionHolds .EQ s14.pstate then get s14 12 else get s14 10)).advancePC := by
      by_cases hc : ConditionHolds .EQ s14.pstate = true <;>
        simp [Program.evalInst,execInstWithSvc,execCondSelect,State.writeReg,State.readReg,hc] <;> rfl
    rw [sel,C14,show get s14 12 = 1 from ((keep13 12 (by decide) (by decide)).trans R12_12),show get s14 10 = 2 from ((keep13 10 (by decide) (by decide)).trans ((keep12 10 (by decide) (by decide)).trans R11_10))]
    simp only [decide_eq_true_eq,nextIndex]
  intro s15 H15 mem15 R15_10 ps15 keep15
  have M15 : s15.mem.read8 = m := by rw [mem15];exact M14
  let uses0 := addr (u64At m (a.view+32))
  have ptr15 : get s15 0 + addr 32 = addr (a.view+32) := by
    rw [show get s15 0 = addr a.view from H15.arg ha 0 (by decide),← BitVec.ofNat_add] <;> rfl
  have read15 := H15.readWord (show Fits (a.view+32) 8 from he.input (by decide : 4 < 6))
    (by intro q hq;simp only [Readable,Within] at hq ⊢;omega)
  refine register ha H15 (by decide) 9 (by decide) (by decide) uses0 rfl rfl ?_
    [⟨false,addr (a.view+32),8⟩] (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr15,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 32)) s15 = _
    rw [loadField _ _ _ _ _ (by rw [ptr15];exact read15.1),ptr15,read15.2,M15] <;> rfl
  intro s16 H16 mem16 R16_9 ps16 keep16
  have M16 : s16.mem.read8 = m := by rw [mem16];exact M15
  let s17 := (s16.setPState (AddWithCarry64 uses0 (~~~0) true).2).advancePC
  have H17 : Ready e m a 0 17 s17 := H16.flags (AddWithCarry64 uses0 (~~~0) true).2
  have S16 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) 0 false) s16 = s17 := by
    change (s16.setPState (AddWithCarry64 (get s16 9) (~~~0) true).2).advancePC = _
    rw [show get s16 9 = uses0 from R16_9]
  refine thenRun (silent ha H16 (by decide) _ rfl rfl rfl S16
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)) ?_
  have C17 : ConditionHolds .EQ s17.pstate = decide (uses0 = 0) := condEQ uses0 0
  have M17 : s17.mem.read8 = m := M16
  let index : BitVec 64 := if uses0 = 0 then 0 else nextIndex
  refine register ha H17 (by decide) 10 (by decide) (by decide) index rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.condSelect .W64 .CSEL (r 10) .xzr (r 10) .EQ) s17 = _
    have sel : e.prog.evalInst (.condSelect .W64 .CSEL (r 10) .xzr (r 10) .EQ) s17 =
        (put s17 10 (if ConditionHolds .EQ s17.pstate then 0 else get s17 10)).advancePC := by
      by_cases hc : ConditionHolds .EQ s17.pstate = true <;>
        simp [Program.evalInst,execInstWithSvc,execCondSelect,State.writeReg,State.readReg,hc] <;> rfl
    rw [sel,C17,show get s17 10 = nextIndex from ((keep16 10 (by decide) (by decide)).trans R15_10)]
    simp only [decide_eq_true_eq,index]
  intro s18 H18 mem18 R18_10 ps18 keep18
  have M18 : s18.mem.read8 = m := by rw [mem18];exact M17
  have W0 : get s18 11 = addr (value m a 0) := by
    simp only [value,Lantern.Reference.NodeGossipState.word,ite_true,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ((keep18 11 (by decide) (by decide)).trans ((keep16 11 (by decide) (by decide)).trans ((keep15 11 (by decide) (by decide)).trans ((keep13 11 (by decide) (by decide)).trans ((keep12 11 (by decide) (by decide)).trans ((keep11 11 (by decide) (by decide)).trans R10_11))))))
  have W1 : get s18 10 = addr (value m a 1) := by
    simp only [value,Lantern.Reference.NodeGossipState.word,ite_true,ite_false,show (1 : Nat) ≠ 0 by decide,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact R18_10
  have c18 : Filled m a 0 s18.mem.read8 := by rw [M18];exact empty ..
  refine store ha he H18 11 1 0 c18 (by decide) (by decide) rfl ?_ W0 _ ?_
  · rw [show get s18 1 = addr a.out from H18.arg ha 1 (by decide),BitVec.add_zero];rfl
  intro s19 H19 keep19 c19
  refine store ha he H19 10 1 8 c19 (by decide) (by decide) rfl ?_ ((keep19 10).trans W1) _ ?_
  · rw [show get s19 1 = addr a.out from H19.arg ha 1 (by decide),← BitVec.ofNat_add];rfl
  intro s20 H20 _ c20
  exact done ha 20 0 (by decide) rfl rfl s20 H20.pc H20.running H20.sp H20.fp H20.saved
    H20.loaded ⟨c20.finish he,c20.frame⟩

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def allowedAccesses (a : Args) : List DataAccess :=
  [⟨false,addr a.view,8⟩,
   ⟨false,addr (a.view+8),8⟩,
   ⟨false,addr (a.view+16),8⟩,
   ⟨false,addr (a.view+24),8⟩,
   ⟨false,addr (a.view+40),8⟩,
   ⟨false,addr (a.view+32),8⟩,
   ⟨true,addr a.out,8⟩,
   ⟨true,addr (a.out+8),8⟩]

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

  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 0) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 8) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 16) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 24) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 40) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact  (inside (off := 32) (w := false) (he.viewFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact (inside (off := 0) (w := true) (he.outFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact (inside (off := 8) (w := true) (he.outFit) (by decide) hq)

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
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 22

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

abbrev ControlTrace := Lantern.Reference.NodeGossipState.ControlTrace (machine) controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 88 then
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
  textBytes := 88
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 88 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 88),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 88 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 88 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 88))]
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 88 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 48 at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_gossip_state
