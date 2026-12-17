import LanternReference.NodeGossipStateDone
import LanternModels.ARM64.lantern_node_gossip_state_doneImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_gossip_state_done

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeGossipStateDone
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 1050000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 24

abbrev words := lantern_node_gossip_state_done.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

private def chooseCC (d l r' : Nat) : Instr :=
  .condSelect .W64 .CSEL (r d) (r l) (r r') .CC

private def chooseEQ (d l r' : Nat) : Instr :=
  .condSelect .W64 .CSEL (r d) (r l) (r r') .EQ

private def clear : Instr := .condSelect .W64 .CSEL (r 9) .xzr (r 9) .EQ

def instrs : Array Instr :=
  #[readField 9 0 0,
    readField 10 1 0,readField 11 1 48,immOp .SUBS 12 11 1,chooseCC 12 11 12,
    .addSubImm .W64 .SUBS .xzr (r 9) 0 false,chooseEQ 12 11 12,
    regOp .SUBS .xzr (r 9) (r 10),chooseEQ 12 12 11,clear,publish 12 1 48,
    readField 10 1 56,readField 11 1 104,immOp .SUBS 12 11 1,chooseCC 12 11 12,
    .addSubImm .W64 .SUBS .xzr (r 9) 0 false,chooseEQ 12 11 12,
    regOp .SUBS .xzr (r 9) (r 10),chooseEQ 12 12 11,clear,publish 12 1 104,
    publish 9 2 0,movZ 0 0,retInst]

theorem decoded (i : Fin 24) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 96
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 24} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 96 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 96 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 24}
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
    p.evalInst (immOp .ADD j b 1) s = (put s j (get s b + 1)).advancePC := by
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

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    result m a (get f 0).toNat f.mem.read8 ∧ (∀ p, ¬Writable a p → f.mem.read8 p = m p)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {n i : Nat}

private theorem Ready.advance (h : Ready e m a n i s) (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 12)
    (v : BitVec 64) : Ready e m a n (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.sp,h.fp,?_,h.loaded,?_,h.read,h.write⟩
  · intro r l u
    rw [getNext,getPutOther _ _ _ _ (apartReg l u (by omega : j < 18)),h.saved r l u]
  intro r hr
  have ne : BitVec.ofNat 5 r ≠ BitVec.ofNat 5 j := by
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at this
    omega
  rw [getNext,getPutOther _ _ _ _ ne,h.args r hr]

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 24)
    (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 12) (v : BitVec 64)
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




private theorem store (ha : admitted e m a) (h : Ready e m a n i s)
    (src base off out : Nat) (v : BitVec 64) (hf : Fits out 8)
    (allow : ∀ p, Within out 8 p → Writable a p)
    (hi : i < 24) (fetchOp : (instrs)[i]! = publish src base (addr off))
    (ptr : get s base + addr off = addr out) (val : get s src = v) (log : List Event)
    (next : ∀ t, Ready e m a n (i+1) t → (∀ j, get t j = get s j) →
      HoldsU64 t.mem.read8 out v.toNat → (∀ p, ¬Within out 8 p → t.mem.read8 p = s.mem.read8 p) →
      Runs e m a t log) :
    Runs e m a s (wr e i out::log) := by
  let post := s.mem.write64 (addr out) v
  let t := (s.setMem post).advancePC
  have dest : get s base + addr off = addr out := by
    exact ptr
  have perm : s.mem.canWrite (get s base + addr off) 8 = true := by
    rw [dest]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (allow _
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  have step : Fragment e s t (wr e i out) := by
    apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals rw [fetchOp]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ perm,dest,val]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) dest,rfl⟩
  have ht : Ready e m a n (i+1) t := by
    refine ⟨advancePcAt (s := s.setMem post) h.pc,h.running,h.sp,h.fp,h.saved,?_,h.args,?_,?_⟩
    · exact codeAfterStore ha.1 hf v (fun q hq => ha.2.dataApart q (allow _ hq)) h.loaded
    · intro p hp
      have hr := h.read p hp
      change post.canRead p 1 = true
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hl : s.mem.isLazyFree p = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr out) p v hl]
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp
  obtain ⟨f,walk,rest⟩ := next t ht (fun _ => rfl)
    ⟨v.isLt,readLE_write64 s.mem _ v hf⟩ (read8_write64_outside s.mem _ hf v)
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


private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 24)
    (hz : (instrs)[i]! = movZ 0 status) (hr : (instrs)[i+1]! = retInst)
    (s : State) (ps : s.pc = pcAt e i) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j)
    (hc : e.prog.CodeLoaded s.mem)
    (post : result m a (status.zeroExtend 64).toNat s.mem.read8 ∧ (∀ p, ¬Writable a p → s.mem.read8 p = m p)) :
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


private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem selectCC (p : Program) (s : State) (d l j : Nat) :
    p.evalInst (chooseCC d l j) s =
      (put s d (if ConditionHolds .CC s.pstate then get s l else get s j)).advancePC := by
  unfold Program.evalInst execInstWithSvc chooseCC execCondSelect
  by_cases hc : ConditionHolds .CC s.pstate = true <;>
    simp [State.writeReg, State.readReg, hc] <;> rfl

private theorem selectEQ (p : Program) (s : State) (d l j : Nat) :
    p.evalInst (chooseEQ d l j) s =
      (put s d (if ConditionHolds .EQ s.pstate then get s l else get s j)).advancePC := by
  unfold Program.evalInst execInstWithSvc chooseEQ execCondSelect
  by_cases hc : ConditionHolds .EQ s.pstate = true <;>
    simp [State.writeReg, State.readReg, hc] <;> rfl

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl


private theorem clearStep (p : Program) (s : State) :
    p.evalInst clear s = (put s 9 (if ConditionHolds .EQ s.pstate then 0 else get s 9)).advancePC := by
  unfold Program.evalInst execInstWithSvc clear execCondSelect
  by_cases hc : ConditionHolds .EQ s.pstate = true <;>
    simp [State.writeReg, State.readReg, hc] <;> rfl

private theorem subs (p : Program) (s : State) :
    p.evalInst (immOp .SUBS 12 11 1) s =
      ((put s 12 (get s 11 - 1)).setPState (AddWithCarry64 (get s 11) (~~~1) true).2).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.readReg]
  have h := subResult (get s 11) (1 : BitVec 64)
  change (AddWithCarry64 (get s 11) 18446744073709551614#64 true).1 = _ at h
  rw [h];rfl

private theorem arithmetic (id key n : BitVec 64) :
    (if id = key then (if id = 0 then n else if n < 1 then n else n-1) else n) = decrease id key n := by
  have h : n < 1 ↔ n = 0 := by bv_omega
  by_cases eq : id = key
  · rw [ite_eq_left eq]
    by_cases z : id = 0
    · simp only [decrease,ite_eq_left z,ite_eq_right (show ¬(id = key ∧ id ≠ 0 ∧ n ≠ 0) from fun k => k.2.1 z)]
    rw [ite_eq_right z,decrease]
    by_cases less : n < 1
    · rw [ite_eq_left less,ite_eq_right (fun k => k.2.2 (h.mp less))]
    · rw [ite_eq_right less,ite_eq_left ⟨eq,z,fun he => less (h.mpr he)⟩]
  · rw [ite_eq_right eq,decrease,ite_eq_right (fun k => eq k.1)]

private theorem Ready.flags (h : Ready e m a n i s) (p : PState) :
    Ready e m a n (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.args,h.read,h.write⟩

private theorem Ready.dec (h : Ready e m a n i s) (v : BitVec 64) (p : PState) :
    Ready e m a n (i+1) ((put s 12 v).setPState p).advancePC := by
  have w := h.advance 12 (by decide) (by decide) v
  exact ⟨w.pc,w.running,w.sp,w.fp,w.saved,w.loaded,w.args,w.read,w.write⟩

private theorem silent (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 24)
    {t : State} (op : Instr) (dec : (instrs)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (obs : event op s = quiet e i) : Fragment e s t (quiet e i) := by
  apply one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [dec];assumption

private theorem compute0 (ha : admitted e m a) {s2 : State} (H2 : Ready e m a 0 3 s2)
    (id k n : BitVec 64) (id2 : get s2 9 = id) (k2 : get s2 10 = k) (val2 : get s2 11 = n)
    (log : List Event)
    (next : ∀ t, Ready e m a 0 10 t → t.mem = s2.mem → get t 9 = rest id k →
      get t 12 = decrease id k n → Runs e m a t log) :
    Runs e m a s2 (quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: quiet e 8 :: quiet e 9 :: log) := by
  let z := if n < 1 then n else n-1
  let nz := if id = 0 then n else z
  let result := decrease id k n
  let s3 := ((put s2 12 (n-1)).setPState (AddWithCarry64 n (~~~1) true).2).advancePC
  let s4 := (put s3 12 z).advancePC
  let s5 := (s4.setPState (AddWithCarry64 id (~~~0) true).2).advancePC
  let s6 := (put s5 12 nz).advancePC
  let s7 := (s6.setPState (AddWithCarry64 id (~~~k) true).2).advancePC
  let s8 := (put s7 12 result).advancePC
  let s9 := (put s8 9 (rest id k)).advancePC
  have H3 : Ready e m a 0 4 s3 := H2.dec (n-1) (AddWithCarry64 n (~~~1) true).2
  have H4 : Ready e m a 0 5 s4 := H3.advance 12 (by decide) (by decide) z
  have H5 : Ready e m a 0 6 s5 := H4.flags (AddWithCarry64 id (~~~0) true).2
  have H6 : Ready e m a 0 7 s6 := H5.advance 12 (by decide) (by decide) nz
  have H7 : Ready e m a 0 8 s7 := H6.flags (AddWithCarry64 id (~~~k) true).2
  have H8 : Ready e m a 0 9 s8 := H7.advance 12 (by decide) (by decide) result
  have H9 : Ready e m a 0 10 s9 := H8.advance 9 (by decide) (by decide) (rest id k)
  have C3 : ConditionHolds .CC s3.pstate = decide (n < 1) := condCC n 1
  have C5 : ConditionHolds .EQ s5.pstate = decide (id = 0) := condEQ id 0
  have C7 : ConditionHolds .EQ s7.pstate = decide (id = k) := condEQ id k
  have C8 : ConditionHolds .EQ s8.pstate = decide (id = k) := C7
  have S2 : e.prog.evalInst (immOp .SUBS 12 11 1) s2 = s3 := by rw [subs,val2]
  have S3 : e.prog.evalInst (chooseCC 12 11 12) s3 = s4 := by
    rw [selectCC,C3]
    simp (config := {decide := true}) only [s3,getNext,getPS,getPutOther,getPutSame,val2,decide_eq_true_eq]
    <;> rfl
  have S4 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) 0 false) s4 = s5 := by
    change (s4.setPState (AddWithCarry64 (get s4 9) (~~~0) true).2).advancePC = _
    simp (config := {decide := true}) only [s4,s3,getNext,getPS,getPutOther,id2]
    <;> rfl
  have S5 : e.prog.evalInst (chooseEQ 12 11 12) s5 = s6 := by
    rw [selectEQ,C5]
    simp (config := {decide := true}) only [s5,s4,s3,getNext,getPS,getPutOther,getPutSame,val2,decide_eq_true_eq]
    <;> rfl
  have S6 : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s6 = s7 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s6,s5,s4,s3,getNext,getPS,getPutOther,id2,k2]
    <;> rfl
  have S7 : e.prog.evalInst (chooseEQ 12 12 11) s7 = s8 := by
    rw [selectEQ,C7]
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,getNext,getPS,getPutOther,getPutSame,val2,decide_eq_true_eq]
    have eq : (if id = k then nz else n) = result := arithmetic id k n
    rw [eq]
  have S8 : e.prog.evalInst clear s8 = s9 := by
    rw [clearStep,C8]
    simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,getNext,getPS,getPutOther,id2,decide_eq_true_eq]
    <;> rfl
  refine thenRun (silent ha H2 (by decide) _ rfl rfl rfl S2
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H3 (by decide) _ rfl rfl rfl S3
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H4 (by decide) _ rfl rfl rfl S4
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H5 (by decide) _ rfl rfl rfl S5
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H6 (by decide) _ rfl rfl rfl S6
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H7 (by decide) _ rfl rfl rfl S7
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H8 (by decide) _ rfl rfl rfl S8
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)) ?_
  refine next s9 H9 rfl ?_ ?_
  · simp (config := {decide := true}) only [s9,getNext,getPutSame]
  · simp (config := {decide := true}) only [s9,s8,getNext,getPutOther,getPutSame]
    <;> rfl

private theorem row0 (ha : admitted e m a) (he : Entry m a) (H0 : Ready e m a 0 1 s)
    (filled : Filled m a 0 s.mem.read8)
    (val : get s 9 = word m a.id)
    (key : u64At s.mem.read8 (a.rows+0) = u64At m (a.rows+0))
    (count : u64At s.mem.read8 (a.rows+48) = u64At m (a.rows+48))
    (log : List Event)
    (next : ∀ t, Ready e m a 0 11 t → Filled m a 1 t.mem.read8 →
      get t 9 = leftId m a → (∀ p, ¬Within (a.rows+48) 8 p → t.mem.read8 p = s.mem.read8 p) → Runs e m a t log) :
    Runs e m a s (rd e 1 (a.rows+0) 8 :: rd e 2 (a.rows+48) 8 ::
      quiet e 3 :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: quiet e 8 :: quiet e 9 ::
      wr e 10 (a.rows+48) :: log) := by
  let id := word m a.id
  let k := word m (a.rows+0)
  let n := word m (a.rows+48)
  let s0 := s
  have ptr0 : get s0 1 + addr 0 = addr (a.rows+0) := by
    rw [show get s0 1 = addr a.rows from H0.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read0 := H0.readWord (he.sub (by decide : 0+8 ≤ 112)) (fun _ hp => allowRead (by decide : 0+8 ≤ 112) hp)
  refine register ha H0 (by decide) 10 (by decide) (by decide) k rfl rfl ?_
    [⟨false,addr (a.rows+0),8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 1 (addr 0)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,key];rfl
  intro s1 H1 mem1 val1 keep1
  have ptr1 : get s1 1 + addr 48 = addr (a.rows+48) := by
    rw [show get s1 1 = addr a.rows from H1.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read1 := H1.readWord (he.sub (by decide : 48+8 ≤ 112)) (fun _ hp => allowRead (by decide : 48+8 ≤ 112) hp)
  refine register ha H1 (by decide) 11 (by decide) (by decide) n rfl rfl ?_
    [⟨false,addr (a.rows+48),8⟩] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr1,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 1 (addr 48)) s1 = _
    rw [loadField _ _ _ _ _ (by rw [ptr1];exact read1.1),ptr1,read1.2,mem1,count];rfl
  intro s2 H2 mem2 val2 keep2
  have id2 : get s2 9 = id := (keep2 9 (by decide) (by decide)).trans ((keep1 9 (by decide) (by decide)).trans val)
  have k2 : get s2 10 = k := (keep2 10 (by decide) (by decide)).trans val1
  refine compute0 ha H2 id k n id2 k2 val2 _ ?_
  intro s9 H9 mem9 id9 result9
  have ptr9 : get s9 1 + addr 48 = addr (a.rows+48) := by
    rw [show get s9 1 = addr a.rows from H9.arg ha 1 (by decide),← BitVec.ofNat_add]
  refine store ha H9 12 1 48 (a.rows+48) (output m a 0) (he.sub (by decide))
    (fun _ hp => offsetWrite (by decide : 0 < 3) hp) (by decide) rfl ptr9 result9 _ ?_
  intro t ht keep w outside
  have mem : s9.mem = s.mem := mem9.trans (mem2.trans mem1)
  change ∀ p, ¬Within (a.rows+48) 8 p → t.mem.read8 p = s9.mem.read8 p at outside
  rw [mem] at outside
  refine next t ht (filled.next he (by decide) w outside) ?_ outside
  rw [keep]
  exact id9

private theorem compute1 (ha : admitted e m a) {s2 : State} (H2 : Ready e m a 0 13 s2)
    (id k n : BitVec 64) (id2 : get s2 9 = id) (k2 : get s2 10 = k) (val2 : get s2 11 = n)
    (log : List Event)
    (next : ∀ t, Ready e m a 0 20 t → t.mem = s2.mem → get t 9 = rest id k →
      get t 12 = decrease id k n → Runs e m a t log) :
    Runs e m a s2 (quiet e 13 :: quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 :: log) := by
  let z := if n < 1 then n else n-1
  let nz := if id = 0 then n else z
  let result := decrease id k n
  let s3 := ((put s2 12 (n-1)).setPState (AddWithCarry64 n (~~~1) true).2).advancePC
  let s4 := (put s3 12 z).advancePC
  let s5 := (s4.setPState (AddWithCarry64 id (~~~0) true).2).advancePC
  let s6 := (put s5 12 nz).advancePC
  let s7 := (s6.setPState (AddWithCarry64 id (~~~k) true).2).advancePC
  let s8 := (put s7 12 result).advancePC
  let s9 := (put s8 9 (rest id k)).advancePC
  have H3 : Ready e m a 0 14 s3 := H2.dec (n-1) (AddWithCarry64 n (~~~1) true).2
  have H4 : Ready e m a 0 15 s4 := H3.advance 12 (by decide) (by decide) z
  have H5 : Ready e m a 0 16 s5 := H4.flags (AddWithCarry64 id (~~~0) true).2
  have H6 : Ready e m a 0 17 s6 := H5.advance 12 (by decide) (by decide) nz
  have H7 : Ready e m a 0 18 s7 := H6.flags (AddWithCarry64 id (~~~k) true).2
  have H8 : Ready e m a 0 19 s8 := H7.advance 12 (by decide) (by decide) result
  have H9 : Ready e m a 0 20 s9 := H8.advance 9 (by decide) (by decide) (rest id k)
  have C3 : ConditionHolds .CC s3.pstate = decide (n < 1) := condCC n 1
  have C5 : ConditionHolds .EQ s5.pstate = decide (id = 0) := condEQ id 0
  have C7 : ConditionHolds .EQ s7.pstate = decide (id = k) := condEQ id k
  have C8 : ConditionHolds .EQ s8.pstate = decide (id = k) := C7
  have S2 : e.prog.evalInst (immOp .SUBS 12 11 1) s2 = s3 := by rw [subs,val2]
  have S3 : e.prog.evalInst (chooseCC 12 11 12) s3 = s4 := by
    rw [selectCC,C3]
    simp (config := {decide := true}) only [s3,getNext,getPS,getPutOther,getPutSame,val2,decide_eq_true_eq]
    <;> rfl
  have S4 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) 0 false) s4 = s5 := by
    change (s4.setPState (AddWithCarry64 (get s4 9) (~~~0) true).2).advancePC = _
    simp (config := {decide := true}) only [s4,s3,getNext,getPS,getPutOther,id2]
    <;> rfl
  have S5 : e.prog.evalInst (chooseEQ 12 11 12) s5 = s6 := by
    rw [selectEQ,C5]
    simp (config := {decide := true}) only [s5,s4,s3,getNext,getPS,getPutOther,getPutSame,val2,decide_eq_true_eq]
    <;> rfl
  have S6 : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s6 = s7 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s6,s5,s4,s3,getNext,getPS,getPutOther,id2,k2]
    <;> rfl
  have S7 : e.prog.evalInst (chooseEQ 12 12 11) s7 = s8 := by
    rw [selectEQ,C7]
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,getNext,getPS,getPutOther,getPutSame,val2,decide_eq_true_eq]
    have eq : (if id = k then nz else n) = result := arithmetic id k n
    rw [eq]
  have S8 : e.prog.evalInst clear s8 = s9 := by
    rw [clearStep,C8]
    simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,getNext,getPS,getPutOther,id2,decide_eq_true_eq]
    <;> rfl
  refine thenRun (silent ha H2 (by decide) _ rfl rfl rfl S2
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H3 (by decide) _ rfl rfl rfl S3
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H4 (by decide) _ rfl rfl rfl S4
    (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H5 (by decide) _ rfl rfl rfl S5
    (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H6 (by decide) _ rfl rfl rfl S6
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H7 (by decide) _ rfl rfl rfl S7
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)) ?_
  refine thenRun (silent ha H8 (by decide) _ rfl rfl rfl S8
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩)) ?_
  refine next s9 H9 rfl ?_ ?_
  · simp (config := {decide := true}) only [s9,getNext,getPutSame]
  · simp (config := {decide := true}) only [s9,s8,getNext,getPutOther,getPutSame]
    <;> rfl

private theorem row1 (ha : admitted e m a) (he : Entry m a) (H0 : Ready e m a 0 11 s)
    (filled : Filled m a 1 s.mem.read8)
    (val : get s 9 = leftId m a)
    (key : u64At s.mem.read8 (a.rows+56) = u64At m (a.rows+56))
    (count : u64At s.mem.read8 (a.rows+104) = u64At m (a.rows+104))
    (log : List Event)
    (next : ∀ t, Ready e m a 0 21 t → Filled m a 2 t.mem.read8 →
      get t 9 = output m a 2 → (∀ p, ¬Within (a.rows+104) 8 p → t.mem.read8 p = s.mem.read8 p) → Runs e m a t log) :
    Runs e m a s (rd e 11 (a.rows+56) 8 :: rd e 12 (a.rows+104) 8 ::
      quiet e 13 :: quiet e 14 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: quiet e 18 :: quiet e 19 ::
      wr e 20 (a.rows+104) :: log) := by
  let id := leftId m a
  let k := word m (a.rows+56)
  let n := word m (a.rows+104)
  let s0 := s
  have ptr0 : get s0 1 + addr 56 = addr (a.rows+56) := by
    rw [show get s0 1 = addr a.rows from H0.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read0 := H0.readWord (he.sub (by decide : 56+8 ≤ 112)) (fun _ hp => allowRead (by decide : 56+8 ≤ 112) hp)
  refine register ha H0 (by decide) 10 (by decide) (by decide) k rfl rfl ?_
    [⟨false,addr (a.rows+56),8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 1 (addr 56)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,key];rfl
  intro s1 H1 mem1 val1 keep1
  have ptr1 : get s1 1 + addr 104 = addr (a.rows+104) := by
    rw [show get s1 1 = addr a.rows from H1.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read1 := H1.readWord (he.sub (by decide : 104+8 ≤ 112)) (fun _ hp => allowRead (by decide : 104+8 ≤ 112) hp)
  refine register ha H1 (by decide) 11 (by decide) (by decide) n rfl rfl ?_
    [⟨false,addr (a.rows+104),8⟩] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr1,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 1 (addr 104)) s1 = _
    rw [loadField _ _ _ _ _ (by rw [ptr1];exact read1.1),ptr1,read1.2,mem1,count];rfl
  intro s2 H2 mem2 val2 keep2
  have id2 : get s2 9 = id := (keep2 9 (by decide) (by decide)).trans ((keep1 9 (by decide) (by decide)).trans val)
  have k2 : get s2 10 = k := (keep2 10 (by decide) (by decide)).trans val1
  refine compute1 ha H2 id k n id2 k2 val2 _ ?_
  intro s9 H9 mem9 id9 result9
  have ptr9 : get s9 1 + addr 104 = addr (a.rows+104) := by
    rw [show get s9 1 = addr a.rows from H9.arg ha 1 (by decide),← BitVec.ofNat_add]
  refine store ha H9 12 1 104 (a.rows+104) (output m a 1) (he.sub (by decide))
    (fun _ hp => offsetWrite (by decide : 1 < 3) hp) (by decide) rfl ptr9 result9 _ ?_
  intro t ht keep w outside
  have mem : s9.mem = s.mem := mem9.trans (mem2.trans mem1)
  change ∀ p, ¬Within (a.rows+104) 8 p → t.mem.read8 p = s9.mem.read8 p at outside
  rw [mem] at outside
  refine next t ht (filled.next he (by decide) w outside) ?_ outside
  rw [keep]
  exact id9

def footprint (e : Env) (a : Args) : List Event :=
  [rd e 0 a.id 8,rd e 1 a.rows 8,rd e 2 (a.rows+48) 8,
   quiet e 3,quiet e 4,quiet e 5,quiet e 6,quiet e 7,quiet e 8,quiet e 9,wr e 10 (a.rows+48),
   rd e 11 (a.rows+56) 8,rd e 12 (a.rows+104) 8,
   quiet e 13,quiet e 14,quiet e 15,quiet e 16,quiet e 17,quiet e 18,quiet e 19,wr e 20 (a.rows+104),
   wr e 21 a.out,quiet e 22,quiet e 23]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2⟩



  have M0 : s0.mem.read8 = m := funext h.memory

  have ptr0 : get s0 0 + addr 0 = addr a.id := by
    rw [show get s0 0 = addr a.id from H0.arg ha 0 (by decide),BitVec.add_zero]
  have read0 := H0.readWord he.idFit (fun _ hp => .inl hp)
  refine register ha H0 (by decide) 9 (by decide) (by decide) (addr (u64At m a.id)) rfl rfl ?_
    [⟨false,addr a.id,8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 0)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,M0]
  intro s1 H1 mem1 val1 keep1
  have M1 : s1.mem.read8 = m := by rw [mem1,M0]

  refine row0 ha he H1 (by rw [M1];exact empty ..) val1 (by rw [M1]) (by rw [M1]) _ ?_
  intro s11 H11 f11 v11 first
  rw [M1] at first
  refine row1 ha he H11 f11 v11 (nextRow he first (by decide) (by decide))
    (nextRow he first (by decide) (by decide)) _ ?_
  intro s21 H21 f21 v21 _
  refine store ha H21 9 2 0 a.out (output m a 2) he.outFit (fun _ hp => .inl hp)
    (by decide) rfl ?_ v21 _ ?_
  · rw [show get s21 2 = addr a.out from H21.arg ha 2 (by decide),BitVec.add_zero]
  intro s22 H22 _ w last
  have f22 := f21.next he (by decide) w last
  exact done ha 22 0 (by decide) rfl rfl s22 H22.pc H22.running H22.sp H22.fp H22.saved H22.loaded
    ⟨f22.finish he,f22.frame⟩

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def allowedAccesses (a : Args) : List DataAccess :=
  [⟨false,addr a.id,8⟩,
   ⟨false,addr a.rows,8⟩,
   ⟨false,addr (a.rows+48),8⟩,
   ⟨true,addr (a.rows+48),8⟩,
   ⟨false,addr (a.rows+56),8⟩,
   ⟨false,addr (a.rows+104),8⟩,
   ⟨true,addr (a.rows+104),8⟩,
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

  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 0) (w := false) (he.idFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 0) (w := false) (he.rowsFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 48) (w := false) (he.rowsFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (Or.inl (inside (off := 0) (w := true) (he.wordFit (by decide : 0 < 3)) (by decide) hq))
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 56) (w := false) (he.rowsFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 104) (w := false) (he.rowsFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (Or.inr (inside (off := 0) (w := true) (he.wordFit (by decide : 1 < 3)) (by decide) hq))
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 0) (w := true) (he.outFit) (by decide) hq)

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
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 24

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

abbrev ControlTrace := Lantern.Reference.NodeGossipStateDone.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, quiet, rd, wr, pcAt, hp.1, hp.2.2.2.2.2.1]



private def sampleArgs : Args := ⟨0x2000038, 0x2100000, 0x2200000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 96 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.id)).write 1 (addr sampleArgs.rows)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 96
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 96 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 96),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 96 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96))]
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
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8) ∨ (0x2100030 ≤ q.toNat ∧ q.toNat < 0x2100030 + 8) ∨ (0x2100068 ≤ q.toNat ∧ q.toNat < 0x2100068 + 8) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 96 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 112) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8) ∨ (0x2100030 ≤ q.toNat ∧ q.toNat < 0x2100030 + 8) ∨ (0x2100068 ≤ q.toNat ∧ q.toNat < 0x2100068 + 8) at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_gossip_state_done
