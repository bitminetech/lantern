import LanternReference.NodePoolCheckDone
import LanternModels.ARM64.lantern_node_pool_check_doneImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_pool_check_done

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePoolCheckDone
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 20

abbrev words := lantern_node_pool_check_done.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

private def choose (d : Nat) : Instr :=
  .condSelect .W64 .CSEL (r d) (r 12) .xzr .EQ
private def clear : Instr :=
  .condSelect .W64 .CSEL (r 12) .xzr (r 12) .EQ
private def cmpI (j : Nat) (v : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr (r j) v false

def instrs : Array Instr :=
  #[readField 9 0 48,readField 10 1 16,movZ 12 1,regOp .SUBS .xzr (r 9) (r 10),
    choose 12,readField 9 1 0,cmpI 9 0,clear,
    readField 11 1 8,cmpI 11 2,choose 12,readField 9 0 72,
    cmpI 9 0,choose 13,regOp .SUB (r 12) (r 12) (r 13),regOp .SUB (r 11) (r 11) (r 13),
    publish 11 1 8,publish 12 2 0,movZ 0 0,retInst]

theorem decoded (i : Fin 20) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 80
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 20} (pc : s.pc = pcAt e i.val) :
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

private theorem Ready.advance (h : Ready e m a n i s) (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 13)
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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 20)
    (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 13) (v : BitVec 64)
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
    (hi : i < 20) (fetchOp : (instrs)[i]! = publish src base (addr off))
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


private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 20)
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


private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega


private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl


private theorem chooseStep (p : Program) (s : State) (d : Nat) :
    p.evalInst (choose d) s = (put s d (if ConditionHolds .EQ s.pstate then get s 12 else 0)).advancePC := by
  unfold Program.evalInst execInstWithSvc choose execCondSelect
  by_cases hc : ConditionHolds .EQ s.pstate = true <;>
    simp [State.writeReg, State.readReg, hc] <;> rfl

private theorem clearStep (p : Program) (s : State) :
    p.evalInst clear s = (put s 12 (if ConditionHolds .EQ s.pstate then 0 else get s 12)).advancePC := by
  unfold Program.evalInst execInstWithSvc clear execCondSelect
  by_cases hc : ConditionHolds .EQ s.pstate = true <;>
    simp [State.writeReg, State.readReg, hc] <;> rfl

private theorem arith (d k t n : BitVec 64) :
    (if n = 2 then (if t = 0 then 0 else if d = k then 1 else 0) else 0) = eligible d k t n := by
  unfold eligible
  by_cases x : d = k <;> by_cases y : t = 0 <;> by_cases w : n = 2 <;>
    simp only [ne_eq,x,y,w,not_true_eq_false,not_false_eq_true,ite_true,ite_false,and_true,false_and,true_and,and_false]

private theorem Ready.flags (h : Ready e m a n i s) (p : PState) :
    Ready e m a n (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.sp,h.fp,h.saved,h.loaded,h.args,h.read,h.write⟩

private theorem silent (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 20)
    {t : State} (op : Instr) (dec : (instrs)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (obs : event op s = quiet e i) : Fragment e s t (quiet e i) := by
  apply one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [dec];assumption

def footprint (e : Env) (a : Args) : List Event :=
  [rd e 0 (a.event+48) 8,rd e 1 (a.rows+16) 8,quiet e 2,quiet e 3,
   quiet e 4,rd e 5 a.rows 8,quiet e 6,quiet e 7,
   rd e 8 (a.rows+8) 8,quiet e 9,quiet e 10,rd e 11 (a.event+72) 8,
   quiet e 12,quiet e 13,quiet e 14,quiet e 15,
   wr e 16 (a.rows+8),wr e 17 a.out,quiet e 18,quiet e 19]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2⟩



  have M0 : s0.mem.read8 = m := funext h.memory

  let data := word m (a.event+48)
  let stored := word m (a.rows+16)
  let topic := word m a.rows
  let state := word m (a.rows+8)
  let code := word m (a.event+72)
  let same : BitVec 64 := if data = stored then 1 else 0
  let occupied := if topic = 0 then 0 else same
  let live := eligible data stored topic state
  let ok := accepted live code
  have ptr0 : get s0 0 + addr 48 = addr (a.event+48) := by
    rw [show get s0 0 = addr a.event from H0.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read0 := H0.readWord (he.eventSub (by decide : 48+8 ≤ 80)) (fun _ hp => allowEvent (by decide : 48+8 ≤ 80) hp)
  refine register ha H0 (by decide) 9 (by decide) (by decide) data rfl rfl ?_
    [⟨false,addr (a.event+48),8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 48)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,M0];rfl
  intro s1 H1 mem1 R1_9 keep1
  have M1 : s1.mem.read8 = m := by rw [mem1];exact M0
  have ptr1 : get s1 1 + addr 16 = addr (a.rows+16) := by
    rw [show get s1 1 = addr a.rows from H1.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read1 := H1.readWord (he.sub (by decide : 16+8 ≤ 24)) (fun _ hp => allowRead (by decide : 16+8 ≤ 24) hp)
  refine register ha H1 (by decide) 10 (by decide) (by decide) stored rfl rfl ?_
    [⟨false,addr (a.rows+16),8⟩] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr1,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 1 (addr 16)) s1 = _
    rw [loadField _ _ _ _ _ (by rw [ptr1];exact read1.1),ptr1,read1.2,M1];rfl
  intro s2 H2 mem2 R2_10 keep2
  have M2 : s2.mem.read8 = m := by rw [mem2];exact M1
  have R2_9 : get s2 9 = data := (keep2 _ (by decide) (by decide)).trans R1_9
  refine register ha H2 (by decide) 12 (by decide) (by decide) (1 : BitVec 64) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 12 1) s2 = _
    rw [movZStep];rfl
  intro s3 H3 mem3 R3_12 keep3
  have M3 : s3.mem.read8 = m := by rw [mem3];exact M2
  have R3_9 : get s3 9 = data := (keep3 _ (by decide) (by decide)).trans R2_9
  have R3_10 : get s3 10 = stored := (keep3 _ (by decide) (by decide)).trans R2_10
  let s4 := (s3.setPState (AddWithCarry64 data (~~~stored) true).2).advancePC
  have H4 : Ready e m a 0 4 s4 := H3.flags (AddWithCarry64 data (~~~stored) true).2
  have S3 : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s3 = s4 := by
    rw [cmpStep,R3_9,R3_10]
  refine thenRun (silent ha H3 (by decide) _ rfl rfl rfl S3
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)) ?_
  have C4 : ConditionHolds .EQ s4.pstate = decide (data = stored) := condEQ data stored
  refine register ha H4 (by decide) 12 (by decide) (by decide) same rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (choose 12) s4 = _
    rw [chooseStep,C4,show get s4 12 = _ from R3_12]
    simp only [decide_eq_true_eq]
    <;> rfl
  intro s5 H5 mem5 R5_12 keep5
  have M5 : s5.mem.read8 = m := by rw [mem5];exact M3
  have ptr5 : get s5 1 + addr 0 = addr (a.rows+0) := by
    rw [show get s5 1 = addr a.rows from H5.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read5 := H5.readWord (he.sub (by decide : 0+8 ≤ 24)) (fun _ hp => allowRead (by decide : 0+8 ≤ 24) hp)
  refine register ha H5 (by decide) 9 (by decide) (by decide) topic rfl rfl ?_
    [⟨false,addr (a.rows+0),8⟩] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr5,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 1 (addr 0)) s5 = _
    rw [loadField _ _ _ _ _ (by rw [ptr5];exact read5.1),ptr5,read5.2,M5];rfl
  intro s6 H6 mem6 R6_9 keep6
  have M6 : s6.mem.read8 = m := by rw [mem6];exact M5
  have R6_12 : get s6 12 = same := (keep6 _ (by decide) (by decide)).trans R5_12
  let s7 := (s6.setPState (AddWithCarry64 topic (~~~0) true).2).advancePC
  have H7 : Ready e m a 0 7 s7 := H6.flags (AddWithCarry64 topic (~~~0) true).2
  have S6 : e.prog.evalInst (cmpI 9 0) s6 = s7 := by
    change (s6.setPState (AddWithCarry64 (get s6 9) (~~~0) true).2).advancePC = _
    rw [R6_9]
  refine thenRun (silent ha H6 (by decide) _ rfl rfl rfl S6
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)) ?_
  have C7 : ConditionHolds .EQ s7.pstate = decide (topic = 0) := condEQ topic 0
  refine register ha H7 (by decide) 12 (by decide) (by decide) occupied rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (clear) s7 = _
    rw [clearStep,C7,show get s7 12 = _ from R6_12]
    simp only [decide_eq_true_eq]
    <;> rfl
  intro s8 H8 mem8 R8_12 keep8
  have M8 : s8.mem.read8 = m := by rw [mem8];exact M6
  have ptr8 : get s8 1 + addr 8 = addr (a.rows+8) := by
    rw [show get s8 1 = addr a.rows from H8.arg ha 1 (by decide),← BitVec.ofNat_add]
  have read8 := H8.readWord (he.sub (by decide : 8+8 ≤ 24)) (fun _ hp => allowRead (by decide : 8+8 ≤ 24) hp)
  refine register ha H8 (by decide) 11 (by decide) (by decide) state rfl rfl ?_
    [⟨false,addr (a.rows+8),8⟩] (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr8,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 1 (addr 8)) s8 = _
    rw [loadField _ _ _ _ _ (by rw [ptr8];exact read8.1),ptr8,read8.2,M8];rfl
  intro s9 H9 mem9 R9_11 keep9
  have M9 : s9.mem.read8 = m := by rw [mem9];exact M8
  have R9_12 : get s9 12 = occupied := (keep9 _ (by decide) (by decide)).trans R8_12
  let s10 := (s9.setPState (AddWithCarry64 state (~~~2) true).2).advancePC
  have H10 : Ready e m a 0 10 s10 := H9.flags (AddWithCarry64 state (~~~2) true).2
  have S9 : e.prog.evalInst (cmpI 11 2) s9 = s10 := by
    change (s9.setPState (AddWithCarry64 (get s9 11) (~~~2) true).2).advancePC = _
    rw [R9_11]
  refine thenRun (silent ha H9 (by decide) _ rfl rfl rfl S9
    (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)) ?_
  have C10 : ConditionHolds .EQ s10.pstate = decide (state = 2) := condEQ state 2
  refine register ha H10 (by decide) 12 (by decide) (by decide) live rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (choose 12) s10 = _
    rw [chooseStep,C10,show get s10 12 = _ from R9_12]
    simp only [decide_eq_true_eq]
    rw [show (if state = 2 then occupied else 0) = live from arith data stored topic state]
  intro s11 H11 mem11 R11_12 keep11
  have M11 : s11.mem.read8 = m := by rw [mem11];exact M9
  have R11_11 : get s11 11 = state := (keep11 _ (by decide) (by decide)).trans R9_11
  have ptr11 : get s11 0 + addr 72 = addr (a.event+72) := by
    rw [show get s11 0 = addr a.event from H11.arg ha 0 (by decide),← BitVec.ofNat_add]
  have read11 := H11.readWord (he.eventSub (by decide : 72+8 ≤ 80)) (fun _ hp => allowEvent (by decide : 72+8 ≤ 80) hp)
  refine register ha H11 (by decide) 9 (by decide) (by decide) code rfl rfl ?_
    [⟨false,addr (a.event+72),8⟩] (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr11,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 72)) s11 = _
    rw [loadField _ _ _ _ _ (by rw [ptr11];exact read11.1),ptr11,read11.2,M11];rfl
  intro s12 H12 mem12 R12_9 keep12
  have M12 : s12.mem.read8 = m := by rw [mem12];exact M11
  have R12_12 : get s12 12 = live := (keep12 _ (by decide) (by decide)).trans R11_12
  have R12_11 : get s12 11 = state := (keep12 _ (by decide) (by decide)).trans R11_11
  let s13 := (s12.setPState (AddWithCarry64 code (~~~0) true).2).advancePC
  have H13 : Ready e m a 0 13 s13 := H12.flags (AddWithCarry64 code (~~~0) true).2
  have S12 : e.prog.evalInst (cmpI 9 0) s12 = s13 := by
    change (s12.setPState (AddWithCarry64 (get s12 9) (~~~0) true).2).advancePC = _
    rw [R12_9]
  refine thenRun (silent ha H12 (by decide) _ rfl rfl rfl S12
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)) ?_
  have C13 : ConditionHolds .EQ s13.pstate = decide (code = 0) := condEQ code 0
  refine register ha H13 (by decide) 13 (by decide) (by decide) ok rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (choose 13) s13 = _
    rw [chooseStep,C13,show get s13 12 = _ from R12_12]
    simp only [decide_eq_true_eq]
    <;> rfl
  intro s14 H14 mem14 R14_13 keep14
  have M14 : s14.mem.read8 = m := by rw [mem14];exact M12
  have R14_12 : get s14 12 = live := (keep14 _ (by decide) (by decide)).trans R12_12
  have R14_11 : get s14 11 = state := (keep14 _ (by decide) (by decide)).trans R12_11
  refine register ha H14 (by decide) 12 (by decide) (by decide) (live - ok) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 12) (r 12) (r 13)) s14 = _
    rw [subRegStep,R14_12,R14_13]
  intro s15 H15 mem15 R15_12 keep15
  have M15 : s15.mem.read8 = m := by rw [mem15];exact M14
  have R15_11 : get s15 11 = state := (keep15 _ (by decide) (by decide)).trans R14_11
  have R15_13 : get s15 13 = ok := (keep15 _ (by decide) (by decide)).trans R14_13
  refine register ha H15 (by decide) 11 (by decide) (by decide) (state - ok) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .SUB (r 11) (r 11) (r 13)) s15 = _
    rw [subRegStep,R15_11,R15_13]
  intro s16 H16 mem16 R16_11 keep16
  have M16 : s16.mem.read8 = m := by rw [mem16];exact M15
  have R16_12 : get s16 12 = (live - ok) := (keep16 _ (by decide) (by decide)).trans R15_12
  refine store ha H16 11 1 8 (a.rows+8) (output m a 0) (he.sub (by decide))
    (fun _ hp => .inr hp) (by decide) rfl ?_ R16_11 _ ?_
  · rw [show get s16 1 = addr a.rows from H16.arg ha 1 (by decide),← BitVec.ofNat_add]
  intro s17 H17 keep w first
  have f : Filled m a 0 s16.mem.read8 := by rw [M16];exact empty ..
  have f17 := f.next he (by decide) w first
  refine store ha H17 12 2 0 a.out (output m a 1) he.outFit (fun _ hp => .inl hp)
    (by decide) rfl ?_ ((keep 12).trans R16_12) _ ?_
  · rw [show get s17 2 = addr a.out from H17.arg ha 2 (by decide),BitVec.add_zero]
  intro s18 H18 _ w last
  have f18 := f17.next he (by decide) w last
  exact done ha 18 0 (by decide) rfl rfl s18 H18.pc H18.running H18.sp H18.fp H18.saved H18.loaded
    ⟨f18.finish he,f18.frame⟩

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def allowedAccesses (a : Args) : List DataAccess :=
  [⟨false,addr (a.event+48),8⟩,
   ⟨false,addr (a.rows+16),8⟩,
   ⟨false,addr a.rows,8⟩,
   ⟨false,addr (a.rows+8),8⟩,
   ⟨false,addr (a.event+72),8⟩,
   ⟨true,addr (a.rows+8),8⟩,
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

  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 48) (w := false) (he.eventFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 16) (w := false) (he.rowsFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 0) (w := false) (he.rowsFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 8) (w := false) (he.rowsFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 72) (w := false) (he.eventFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 0) (w := true) (he.wordFit (by decide : 0 < 2)) (by decide) hq)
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
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 20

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

abbrev ControlTrace := Lantern.Reference.NodePoolCheckDone.ControlTrace (machine) controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 80 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.event)).write 1 (addr sampleArgs.rows)).write 2 (addr sampleArgs.out)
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
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8) ∨ (0x2100008 ≤ q.toNat ∧ q.toNat < 0x2100008 + 8) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 80) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 24) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8) ∨ (0x2100008 ≤ q.toNat ∧ q.toNat < 0x2100008 + 8) at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_pool_check_done
