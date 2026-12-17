import LanternReference.NodePoolDrop
import LanternModels.ARM64.lantern_node_pool_dropImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_pool_drop

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePoolDrop
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 10 + 6*a.len

abbrev words := lantern_node_pool_drop.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (if src = 31 then .xzr else r src) (.Offset (r base) off)

private def source (s : State) (src : Nat) := if src = 31 then (0 : BitVec 64) else get s src
private def address : Instr := .dataProc3 .W64 .MADD (r 11) (r 9) (r 10) (r 2)
private def move : Instr := .logicalShift .W64 .ORR (r 13) .xzr (r 9) .LSL 0

def instrs : Array Instr :=
  #[readField 9 0 0,movZ 10 96,address,readField 12 11 16,publish 31 11 0,
    readField 13 1 0,immOp .SUB 9 13 1,address,readField 11 11 0,
    .cbz .W64 true (r 11) 12,move,.cbz .W64 true (r 13) (18446744073709551596#64),
    publish 13 1 0,publish 12 3 0,movZ 0 0,retInst]

private theorem moveStep (p : Program) (s : State) :
    p.evalInst move s = (put s 13 (get s 9)).advancePC := by
  simp [move, Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg]
  rw [show s.readReg64 .xzr = 0#64 by rfl,BitVec.zero_or]

private theorem addressStep (p : Program) (s : State) :
    p.evalInst address s = (put s 11 (get s 2 + get s 9 * get s 10)).advancePC := by
  simp only [address,Program.evalInst,execInstWithSvc,execDataProc3,State.writeReg]
  <;> rfl

private theorem decStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 9 13 1) s = (put s 9 (get s 13 - 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg]
  have h := subResult (get s 13) (1 : BitVec 64)
  change (AddWithCarry64 (get s 13) 18446744073709551614#64 true).1 = _ at h
  rw [h];rfl

private theorem branch (p : Program) (s : State) (j : Nat) (d : BitVec 64) :
    p.evalInst (.cbz .W64 true (r j) d) s =
      s.setPC (s.pc + if get s j = 0 then 4 else d) := by
  by_cases hz : s.readReg64 (r j) = 0#64 <;>
    simp [Program.evalInst,execInstWithSvc,State.readReg,Lantern.Proofs.ARM64.lantern_app_store_slot.get,hz,State.advancePC,State.setPC]

theorem decoded (i : Fin 16) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 64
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 16} (pc : s.pc = pcAt e i.val) :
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
      (s.setMem (s.mem.write64 (get s base + off) (source s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases h : src = 31 <;> simp [source,h,Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 64 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 64 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 16}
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
  args : ∀ j, j < 4 → get s j = get e.state j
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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 16)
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
    (hi : i < 16) (fetchOp : (instrs)[i]! = publish src base (addr off))
    (ptr : get s base + addr off = addr out) (val : source s src = v) (log : List Event)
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
    (hj : j < 4) : get s j = addr ((argsList a)[j]'hj) :=
  (h.args j hj).trans (ha.2.argRegs j hj)

private theorem Ready.readWord (h : Ready e m a n i s) {p : Nat}
    (fit : Fits p 8) (allow : ∀ q, Within p 8 q → Readable a q) :
    s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  refine ⟨canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (allow _ (addr_within_sub fit
    (by decide : 0+8 ≤ 8) hj))),?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]


private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 16)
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



private theorem silent (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 16)
    {t : State} (op : Instr) (dec : (instrs)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.prog.evalInst op s = t) (obs : event op s = quiet e i) : Fragment e s t (quiet e i) := by
  apply one (i := ⟨i,bound⟩) ha.1 h.loaded h.running h.pc
  all_goals rw [dec];assumption


private theorem Ready.jump (h : Ready e m a n i s) (j : Nat) (d : BitVec 64)
    (off : addr (4*i) + d = addr (4*j)) : Ready e m a n j (s.setPC (s.pc+d)) :=
  ⟨by change s.pc+d = pcAt e j; rw [h.pc,pcAt,pcAt,BitVec.add_assoc,off],
   h.running,h.sp,h.fp,h.saved,h.loaded,h.args,h.read,h.write⟩


private def probe (e : Env) (a : Args) (j : Nat) : List Event :=
  [quiet e 6,quiet e 7,rd e 8 (row a j) 8,quiet e 9]
private def again (e : Env) : List Event := [quiet e 10,quiet e 11]
private def stop (e : Env) (a : Args) : List Event :=
  [wr e 12 a.count,wr e 13 a.out,quiet e 14,quiet e 15]
private def loopLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  scan m a (probe e a) (again e) (stop e a)
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) : List Event :=
  rd e 0 a.index 8 :: quiet e 1 :: quiet e 2 :: rd e 3 (row a a.pos+16) 8 ::
  wr e 4 (row a a.pos) :: rd e 5 a.count 8 :: loopLog e m a a.len

private theorem finish (ha : admitted e m a) (he : Entry m a) (h : Ready e m a 0 12 s)
    (hc : Cleared m a s.mem.read8) (id : get s 12 = addr (data m a))
    (count : get s 13 = addr (kept m a a.len)) : Runs e m a s (stop e a) := by
  refine store ha h 13 1 0 a.count (addr (kept m a a.len)) he.countFit
    (fun _ hp => .inr (.inl hp)) (by decide) rfl ?_ count _ ?_
  · rw [show get s 1 = addr a.count from h.arg ha 1 (by decide),BitVec.add_zero]
  intro s13 H13 keep w first
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show kept m a a.len < 2^64 from valueLt he 1)] at w
  have f13 := hc.first.next he (by decide) w first
  refine store ha H13 12 3 0 a.out (addr (data m a)) he.outFit (fun _ hp => .inr (.inr hp))
    (by decide) rfl ?_ ((keep 12).trans id) _ ?_
  · rw [show get s13 3 = addr a.out from H13.arg ha 3 (by decide),BitVec.add_zero]
  intro s14 H14 _ w last
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show data m a < 2^64 from valueLt he 2)] at w
  have f14 := f13.next he (by decide) w last
  exact done ha 14 0 (by decide) rfl rfl s14 H14.pc H14.running H14.sp H14.fp H14.saved H14.loaded
    ⟨f14.finish he,f14.frame⟩

private theorem posAddr (he : Entry m a) {j : Nat} (hj : j < a.len) :
    addr j = 0 ↔ j = 0 := by
  have h : j < 2^64 := Nat.lt_trans hj he.bound
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  rfl

private theorem rowAddr (a : Args) (j : Nat) :
    addr a.rows + addr j * 96 = addr (row a j) := by
  unfold row addr
  rw [BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

private theorem back (ha : admitted e m a) (h : Ready e m a 0 11 s)
    (nz : get s 13 ≠ 0) (log : List Event)
    (cont : ∀ t, Ready e m a 0 6 t → t.mem = s.mem → (∀ i, get t i = get s i) → Runs e m a t log) :
    Runs e m a s (quiet e 11 :: log) := by
  have step : e.prog.evalInst (.cbz .W64 true (r 13) 18446744073709551596#64) s =
      s.setPC (s.pc+18446744073709551596#64) := by rw [branch,ite_eq_right nz]
  refine thenRun (silent ha h (by decide) _ rfl rfl rfl step
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)) ?_
  have go (p : BitVec 64) (h' : Ready e m a 0 6 (s.setPC p)) : Runs e m a (s.setPC p) log :=
    cont _ h' rfl (fun _ => rfl)
  exact go _ (h.jump 6 18446744073709551596#64 (by decide))

private theorem walk {s : State} (ha : admitted e m a) (he : Entry m a) (j : Nat)
    (hj : j < a.len) (h : Ready e m a 0 6 s)
    (hc : Cleared m a s.mem.read8) (id : get s 12 = addr (data m a))
    (stride : get s 10 = 96) (count : get s 13 = addr (j+1))
    (answer : kept m a a.len = kept m a (j+1)) :
    Runs e m a s (loopLog e m a (j+1)) := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
  have dec : addr (j+1) - 1 = addr j := by
    unfold addr
    rw [BitVec.ofNat_add]
    exact BitVec.add_sub_cancel ..
  rw [loopLog,scan]
  refine register ha h (by decide) 9 (by decide) (by decide) (addr j) rfl rfl ?_ []
    (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .SUB 9 13 1) s = _
    rw [decStep,count,dec]
  intro u H7 m7 v7 k7
  have stride7 : get u 10 = 96 := (k7 _ (by decide) (by decide)).trans stride
  refine register ha H7 (by decide) 11 (by decide) (by decide) (addr (row a j)) rfl rfl ?_ []
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst address u = _
    rw [addressStep,show get u 2 = addr a.rows from H7.arg ha 2 (by decide),v7,stride7,rowAddr]
  intro v H8 m8 v8 k8
  have ptr : get v 11 + addr 0 = addr (row a j) := by rw [v8,BitVec.add_zero]
  have read := H8.readWord (he.fit hj) (fun _ hp => allowRead hj hp)
  refine register ha H8 (by decide) 11 (by decide) (by decide) (addr (topic m a j)) rfl rfl ?_
    [⟨false,addr (row a j),8⟩] (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 11 (addr 0)) v = _
    rw [loadField _ _ _ _ _ (by rw [ptr];exact read.1),ptr,read.2,m8,m7,hc.read he hj]
  intro w H9 m9 v9 k9
  have id9 : get w 12 = addr (data m a) := by
    rw [k9 _ (by decide) (by decide),k8 _ (by decide) (by decide),k7 _ (by decide) (by decide),id]
  have hc9 : Cleared m a w.mem.read8 := by rw [m9,m8,m7];exact hc
  have flag : get w 11 = 0 ↔ topic m a j = 0 := by
    have lt : topic m a j < 2^64 := by rw [← hc.read he hj];exact SeenSize.u64At_lt _ _
    rw [v9,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt];rfl
  have result : kept m a a.len = if topic m a j = 0 then kept m a j else j+1 := by
    rw [answer];exact trim.eq_2 _ _
  by_cases z : topic m a j = 0
  · rw [ite_eq_left z] at result ⊢
    let t := w.setPC (w.pc+4)
    have step9 : e.prog.evalInst (.cbz .W64 true (r 11) 12) w = t := by
      rw [branch,ite_eq_left (flag.mpr z)]
    refine thenRun (silent ha H9 (by decide) _ rfl rfl rfl step9
      (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)) ?_
    have H10 : Ready e m a 0 10 t := H9.jump 10 4 (by decide)
    have j10 : get t 9 = addr j := by
      change get w 9 = _
      rw [k9 _ (by decide) (by decide),k8 _ (by decide) (by decide),v7]
    refine register ha H10 (by decide) 13 (by decide) (by decide) (addr j) rfl rfl ?_ []
      (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩) _ ?_
    · change e.prog.evalInst move t = _
      rw [moveStep,j10]
    intro b H11 m11 v11 k11
    have id11 : get b 12 = addr (data m a) := (k11 _ (by decide) (by decide)).trans id9
    have hc11 : Cleared m a b.mem.read8 := by rw [m11];exact hc9
    cases j with
    | zero =>
      have step11 : e.prog.evalInst (.cbz .W64 true (r 13) (18446744073709551596#64)) b = b.setPC (b.pc+4) := by
        rw [branch,ite_eq_left (show get b 13 = 0 from v11)]
      refine thenRun (silent ha H11 (by decide) _ rfl rfl rfl step11
        (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)) ?_
      exact finish ha he (H11.jump 12 4 (by decide)) hc11 id11 (by rw [result];exact v11)
    | succ k =>
      have nz : get b 13 ≠ 0 := by rw [ne_eq,v11,posAddr he hj];omega
      have stride11 : get b 10 = 96 := by
        rw [k11 _ (by decide) (by decide)]
        change get w 10 = _
        rw [k9 _ (by decide) (by decide),k8 _ (by decide) (by decide),stride7]
      refine back ha H11 nz _ ?_
      intro y hy my ky
      exact ih k (by omega) (by omega) hy (by rw [my];exact hc11)
        ((ky 12).trans id11) ((ky 10).trans stride11) ((ky 13).trans v11) result
  · rw [ite_eq_right z] at result ⊢
    have step9 : e.prog.evalInst (.cbz .W64 true (r 11) 12) w = w.setPC (w.pc+12) := by
      rw [branch,ite_eq_right (mt flag.mp z)]
    refine thenRun (silent ha H9 (by decide) _ rfl rfl rfl step9
      (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)) ?_
    refine finish ha he (H9.jump 12 12 (by decide)) hc9 id9 ?_
    change get w 13 = _
    rw [k9 _ (by decide) (by decide),k8 _ (by decide) (by decide),k7 _ (by decide) (by decide),count,result]


theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2⟩



  have M0 : s0.mem.read8 = m := funext h.memory


  have ptr0 : get s0 0 + addr 0 = addr a.index := by
    rw [show get s0 0 = addr a.index from H0.arg ha 0 (by decide),BitVec.add_zero]
  have read0 := H0.readWord he.indexFit (fun _ hp => .inl hp)
  refine register ha H0 (by decide) 9 (by decide) (by decide) (addr a.pos) rfl rfl ?_
    [⟨false,addr a.index,8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 0)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,M0,he.selected]
  intro s1 H1 M1 v1 _
  refine register ha H1 (by decide) 10 (by decide) (by decide) 96 rfl rfl ?_ []
    (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 10 96) s1 = _
    rw [movZStep];rfl
  intro s2 H2 M2 v2 k2
  refine register ha H2 (by decide) 11 (by decide) (by decide) (addr (row a a.pos)) rfl rfl ?_ []
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst address s2 = _
    rw [addressStep,show get s2 2 = addr a.rows from H2.arg ha 2 (by decide),
      k2 9 (by decide) (by decide),v1,v2,rowAddr]
  intro s3 H3 M3 v3 k3
  have ptr3 : get s3 11 + addr 16 = addr (row a a.pos+16) := by rw [v3,← BitVec.ofNat_add]
  have read3 := H3.readWord he.dataFit (fun _ hp => allowData he hp)
  refine register ha H3 (by decide) 12 (by decide) (by decide) (addr (data m a)) rfl rfl ?_
    [⟨false,addr (row a a.pos+16),8⟩] (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr3,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 12 11 (addr 16)) s3 = _
    rw [loadField _ _ _ _ _ (by rw [ptr3];exact read3.1),ptr3,read3.2,M3,M2,M1,M0];rfl
  intro s4 H4 M4 v4 k4
  have mem : s4.mem.read8 = m := by rw [M4,M3,M2,M1,M0]
  refine store ha H4 31 11 0 (row a a.pos) 0 (he.fit he.valid) (fun _ hp => .inl hp)
    (by decide) rfl ?_ rfl _ ?_
  · rw [k4 11 (by decide) (by decide),v3,BitVec.add_zero]
  intro s5 H5 k5 w ext
  have f : Filled m a 0 s4.mem.read8 := by rw [mem];exact empty ..
  have hc : Cleared m a s5.mem.read8 := ⟨f.next he (by decide) w ext,by rw [mem] at ext;exact ext⟩
  have ptr5 : get s5 1 + addr 0 = addr a.count := by
    rw [show get s5 1 = addr a.count from H5.arg ha 1 (by decide),BitVec.add_zero]
  have read5 := H5.readWord he.countFit (fun _ hp => .inr (.inl hp))
  refine register ha H5 (by decide) 13 (by decide) (by decide) (addr a.len) rfl rfl ?_
    [⟨false,addr a.count,8⟩] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr5,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 13 1 (addr 0)) s5 = _
    rw [loadField _ _ _ _ _ (by rw [ptr5];exact read5.1),ptr5,read5.2,hc.length he]
  intro s6 H6 M6 v6 k6
  have len := he.valid
  obtain ⟨j,ej⟩ : ∃ j, a.len = j+1 := ⟨a.len-1,by omega⟩
  rw [ej] at v6 ⊢
  refine walk ha he j (by omega) H6 (by rw [M6];exact hc) ?_ ?_ v6 (by rw [ej])
  · rw [k6 _ (by decide) (by decide),k5,v4]
  · rw [k6 _ (by decide) (by decide),k5,k4 _ (by decide) (by decide),k3 _ (by decide) (by decide),v2]

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)



private theorem limit (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (footprint e m a).length ≤ stepBound m a := by
  have bound (j : Nat) : (loopLog e m a j).length ≤ 4+6*j := by
    induction j with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      rw [loopLog,scan,List.length_append]
      have p : (probe e a i).length = 4 := rfl
      rw [p]
      split
      · rw [List.length_append,show (again e).length = 2 by rfl]
        unfold loopLog at ih
        omega
      · rw [show (stop e a).length = 4 by rfl];omega
  have := bound a.len
  simp only [footprint,List.length_cons,stepBound];omega

private theorem visit (he : Entry m a) {ev : Event} (hv : ev ∈ footprint e m a) :
    ev.low = e.state.sp ∧ ev.target = none ∧
      ∀ x ∈ ev.accesses, ∀ q ∈ x.addresses, if x.write then Writable a q else Readable a q := by

  let Good (v : Event) := v.low = e.state.sp ∧ v.target = none ∧
      ∀ x ∈ v.accesses, ∀ q ∈ x.addresses, if x.write then Writable a q else Readable a q
  have read (i p : Nat) (fit : Fits p 8) (ok : ∀ x, Within p 8 x → Readable a x) :
      Good (rd e i p 8) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx q hq
    obtain rfl := List.mem_singleton.mp hx
    exact ok _ (inside (off := 0) (w := false) fit (by decide) hq)
  have write (i p : Nat) (fit : Fits p 8) (ok : ∀ x, Within p 8 x → Writable a x) :
      Good (wr e i p) := by
    refine ⟨rfl,rfl,?_⟩
    intro x hx q hq
    obtain rfl := List.mem_singleton.mp hx
    exact ok _ (inside (off := 0) (w := true) fit (by decide) hq)
  have silent (i : Nat) : Good (quiet e i) := ⟨rfl,rfl,fun _ h => (List.not_mem_nil h).elim⟩
  have endOk (v : Event) (h : v ∈ stop e a) : Good v := by
    simp only [stop,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact write _ _ he.countFit (fun _ h => .inr (.inl h))
    · exact write _ _ he.outFit (fun _ h => .inr (.inr h))
    · exact silent _
    · exact silent _
  have loopOk (j : Nat) (hj : j ≤ a.len) (h : ev ∈ loopLog e m a j) : Good ev := by
    induction j with
    | zero => exact endOk _ h
    | succ j ih =>
      rw [loopLog,scan,List.mem_append] at h
      rcases h with h|h
      · simp only [probe,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl
        · exact silent _
        · exact silent _
        · exact read _ _ (he.fit hj) (fun _ h => allowRead hj h)
        · exact silent _
      split at h
      · rw [List.mem_append] at h
        rcases h with h|h
        · simp only [again,List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl <;> exact silent _
        · exact ih (by omega) h
      · exact endOk _ h
  simp only [footprint,List.mem_cons] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact read _ _ he.indexFit (fun _ hp => .inl hp)
  · exact silent _
  · exact silent _
  · exact read _ _ he.dataFit (fun _ hp => allowData he hp)
  · exact write _ _ (he.fit he.valid) (fun _ h => .inl h)
  · exact read _ _ he.countFit (fun _ h => .inr (.inl h))
  · exact loopOk a.len (Nat.le_refl _) h

private theorem access (e : Env) (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e m a)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx

  obtain ⟨ev,hv,hx⟩ := List.mem_flatMap.mp hx
  rw [← beq_iff_eq.mp hw]
  exact (visit he hv).2.2 x hx q hq

private theorem noCalls (e : Env) (he : Entry m a) : calls e (footprint e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨v,hv,eq⟩ := List.mem_filterMap.mp hc
  simp only [(visit he hv).2.1] at eq
  contradiction

private theorem matching {e' : Env} {m' : Lantern.Reference.Memory} (he : Entry m a)
    (hp : SamePublic e e') (same : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p) :
    footprint e m a = footprint e' m' a := by
  obtain ⟨hb,_,_,_,_,hs,_⟩ := hp
  have pb : probe e a = probe e' a := by funext j;simp only [probe,rd,quiet,pcAt,hb,hs]
  have ag : again e = again e' := by simp only [again,quiet,pcAt,hb,hs]
  have st : stop e a = stop e' a := by simp only [stop,wr,quiet,pcAt,hb,hs]
  unfold footprint loopLog
  rw [pb,ag,st,scanEq he same _ _ _ (Nat.le_refl a.len)]
  simp only [rd,wr,quiet,pcAt,hb,hs]

theorem equal : (spec).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution ha he
  refine ⟨⟨t, project e t (footprint e m a), footprint e m a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => frame q hq,

    fun hn _ _ => (hn postOk.1).elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc

    rw [noCalls e he] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e (footprint e m a) (fun _ hv => (visit he hv).1))
  · exact limit e m a

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp same ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have eq := matching he₁ hp same
  rcases hp with ⟨hb,hz,_,hk,_,hs,_⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes,eq,stack,image,hb,hz,hk,hs]
  refine ⟨hd false,hd true,?_,?_,?_⟩ <;>
    simp only [project,noCalls e₁ he₁,noCalls e₂ he₂] <;> simp only [stackUse,eq,hs] <;> rfl

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.NodePoolDrop.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp same ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  rw [matching he₁ hp same]

private def sampleArgs : Args := ⟨0x2000038,0x2000040,0x2000048,0x20000a8,0,1⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000040 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 64 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.index)).write 1 (addr sampleArgs.count)).write 2 (addr sampleArgs.rows)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 64
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 64 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 64),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 64 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64))]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change (0x2000048 ≤ q.toNat ∧ q.toNat < 0x2000048 + 8) ∨ (0x2000040 ≤ q.toNat ∧ q.toNat < 0x2000040 + 8) ∨ (0x20000a8 ≤ q.toNat ∧ q.toNat < 0x20000a8 + 8) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨ (0x2000040 ≤ q.toNat ∧ q.toNat < 0x2000040 + 8) ∨ (0x2000048 ≤ q.toNat ∧ q.toNat < 0x2000048 + 96) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2000048 ≤ q.toNat ∧ q.toNat < 0x2000048 + 8) ∨ (0x2000040 ≤ q.toNat ∧ q.toNat < 0x2000040 + 8) ∨ (0x20000a8 ≤ q.toNat ∧ q.toNat < 0x20000a8 + 8) at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_pool_drop
