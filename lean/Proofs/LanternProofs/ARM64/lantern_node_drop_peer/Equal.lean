import LanternReference.NodeDropPeer
import LanternModels.ARM64.lantern_node_drop_peerImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_drop_peer

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeDropPeer
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 11000000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 69

abbrev words := lantern_node_drop_peer.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

private def address : Instr := .dataProc3 .W64 .MADD (r 11) (r 9) (r 10) (r 2)

def instrs : Array Instr :=
  #[readField 13 1 0,immOp .SUB 9 13 1,movZ 10 240,address,readField 10 0 0,
    regOp .ADD (r 12) (r 2) (r 10),publish 9 1 0,
    readField 9 11 0,publish 9 12 0,
    readField 9 11 8,publish 9 12 8,
    readField 9 11 16,publish 9 12 16,
    readField 9 11 24,publish 9 12 24,
    readField 9 11 32,publish 9 12 32,
    readField 9 11 40,publish 9 12 40,
    readField 9 11 48,publish 9 12 48,
    readField 9 11 56,publish 9 12 56,
    readField 9 11 64,publish 9 12 64,
    readField 9 11 72,publish 9 12 72,
    readField 9 11 80,publish 9 12 80,
    readField 9 11 88,publish 9 12 88,
    readField 9 11 96,publish 9 12 96,
    readField 9 11 104,publish 9 12 104,
    readField 9 11 112,publish 9 12 112,
    readField 9 11 120,publish 9 12 120,
    readField 9 11 128,publish 9 12 128,
    readField 9 11 136,publish 9 12 136,
    readField 9 11 144,publish 9 12 144,
    readField 9 11 152,publish 9 12 152,
    readField 9 11 160,publish 9 12 160,
    readField 9 11 168,publish 9 12 168,
    readField 9 11 176,publish 9 12 176,
    readField 9 11 184,publish 9 12 184,
    readField 9 11 192,publish 9 12 192,
    readField 9 11 200,publish 9 12 200,
    readField 9 11 208,publish 9 12 208,
    readField 9 11 216,publish 9 12 216,
    readField 9 11 224,publish 9 12 224,
    readField 9 11 232,publish 9 12 232,
    movZ 0 0,retInst]

theorem decoded (i : Fin 69) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 276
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 69} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 276 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 276 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 69}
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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 69)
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
    (hi : i < 69) (fetchOp : (instrs)[i]! = publish src base (addr off))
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


private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 69)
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


private theorem rowAddr (a : Args) (j : Nat) :
    addr a.rows + addr j * 240 = addr (row a j) := by
  unfold row addr
  rw [BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl


private theorem copyWord (ha : admitted e m a) (he : Entry m a) (h : Ready e m a n i s)
    (j : Nat) (hj : j < 30) (hi : i+1 < 69)
    (ld : (instrs)[i]! = readField 9 11 (addr (j*8)))
    (st : (instrs)[i+1]! = publish 9 12 (addr (j*8)))
    (fromRow : get s 11 = addr (row a (a.len-1))) (toRow : get s 12 = addr (row a a.pos))
    (filled : Filled m a (j+1) s.mem.read8) (log : List Event)
    (next : ∀ t, Ready e m a n (i+2) t → get t 11 = addr (row a (a.len-1)) →
      get t 12 = addr (row a a.pos) → Filled m a (j+2) t.mem.read8 → Runs e m a t log) :
    Runs e m a s (rd e i (src a j) 8 :: wr e (i+1) (cell a (j+1)) :: log) := by
  have ptr : get s 11 + addr (j*8) = addr (src a j) := by
    rw [fromRow,← BitVec.ofNat_add];rfl
  have read := h.readWord (he.srcFit hj) (fun _ hp => allowRead he hj hp)
  refine register ha h (by omega) 9 (by decide) (by decide) (addr (value m a (j+1)))
    (by rw [ld];rfl) (by rw [ld];rfl) ?_ [⟨false,addr (src a j),8⟩] ?_ _ ?_
  · rw [ld,loadField _ _ _ _ _ (by rw [ptr];exact read.1),ptr,read.2,filled.pending j hj (by omega)];rfl
  · rw [ld]
    exact (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩)
  intro t ht mt vt kt
  refine store ha ht 9 12 (j*8) (cell a (j+1)) _ (he.wordFit (by omega))
    (fun _ hp => offsetWrite (by omega : j+1 < 31) hp) hi st ?_ vt _ ?_
  · rw [kt _ (by decide) (by decide),toRow,← BitVec.ofNat_add];rfl
  intro v hv kv w frame
  rw [mt] at frame
  rw [show (addr (value m a (j+1))).toNat = value m a (j+1) from
    Nat.mod_eq_of_lt (valueLt he _)] at w
  exact next _ hv ((kv _).trans ((kt _ (by decide) (by decide)).trans fromRow))
    ((kv _).trans ((kt _ (by decide) (by decide)).trans toRow)) (filled.next he (by omega) w frame)

def footprint (e : Env) (a : Args) : List Event :=
  [rd e 0 a.count 8,quiet e 1,quiet e 2,quiet e 3,
   rd e 4 a.index 8,quiet e 5,wr e 6 a.count,rd e 7 (src a 0) 8,
   wr e 8 (cell a 1),rd e 9 (src a 1) 8,wr e 10 (cell a 2),rd e 11 (src a 2) 8,
   wr e 12 (cell a 3),rd e 13 (src a 3) 8,wr e 14 (cell a 4),rd e 15 (src a 4) 8,
   wr e 16 (cell a 5),rd e 17 (src a 5) 8,wr e 18 (cell a 6),rd e 19 (src a 6) 8,
   wr e 20 (cell a 7),rd e 21 (src a 7) 8,wr e 22 (cell a 8),rd e 23 (src a 8) 8,
   wr e 24 (cell a 9),rd e 25 (src a 9) 8,wr e 26 (cell a 10),rd e 27 (src a 10) 8,
   wr e 28 (cell a 11),rd e 29 (src a 11) 8,wr e 30 (cell a 12),rd e 31 (src a 12) 8,
   wr e 32 (cell a 13),rd e 33 (src a 13) 8,wr e 34 (cell a 14),rd e 35 (src a 14) 8,
   wr e 36 (cell a 15),rd e 37 (src a 15) 8,wr e 38 (cell a 16),rd e 39 (src a 16) 8,
   wr e 40 (cell a 17),rd e 41 (src a 17) 8,wr e 42 (cell a 18),rd e 43 (src a 18) 8,
   wr e 44 (cell a 19),rd e 45 (src a 19) 8,wr e 46 (cell a 20),rd e 47 (src a 20) 8,
   wr e 48 (cell a 21),rd e 49 (src a 21) 8,wr e 50 (cell a 22),rd e 51 (src a 22) 8,
   wr e 52 (cell a 23),rd e 53 (src a 23) 8,wr e 54 (cell a 24),rd e 55 (src a 24) 8,
   wr e 56 (cell a 25),rd e 57 (src a 25) 8,wr e 58 (cell a 26),rd e 59 (src a 26) 8,
   wr e 60 (cell a 27),rd e 61 (src a 27) 8,wr e 62 (cell a 28),rd e 63 (src a 28) 8,
   wr e 64 (cell a 29),rd e 65 (src a 29) 8,wr e 66 (cell a 30),quiet e 67,
   quiet e 68]

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2⟩



  have M0 : s0.mem.read8 = m := funext h.memory


  have ptr0 : get s0 1 + addr 0 = addr a.count := by
    rw [show get s0 1 = addr a.count from H0.arg ha 1 (by decide)];exact BitVec.add_zero _
  have read0 := H0.readWord he.countFit (fun _ hp => Or.inr (.inl hp))
  refine register ha H0 (by decide) 13 (by decide) (by decide) (addr a.len) rfl rfl ?_
    [⟨false,addr a.count,8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 13 1 (addr 0)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,M0,he.length]
  intro s1 H1 mem1 v1 keep1
  have M1 : s1.mem.read8 = m := by rw [mem1];exact M0
  refine register ha H1 (by decide) 9 (by decide) (by decide) (addr (a.len-1)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .SUB 9 13 1) s1 = _
    rw [decStep,v1,he.dec]
  intro s2 H2 mem2 v2 keep2
  have M2 : s2.mem.read8 = m := by rw [mem2];exact M1
  refine register ha H2 (by decide) 10 (by decide) (by decide) (240) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 10 240) s2 = _
    rw [movZStep];rfl
  intro s3 H3 mem3 v3 keep3
  have M3 : s3.mem.read8 = m := by rw [mem3];exact M2
  refine register ha H3 (by decide) 11 (by decide) (by decide) (addr (row a (a.len-1))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (address) s3 = _
    rw [addressStep,show get s3 2 = addr a.rows from H3.arg ha 2 (by decide),keep3 9 (by decide) (by decide),v2,v3,rowAddr]
  intro s4 H4 mem4 v4 keep4
  have M4 : s4.mem.read8 = m := by rw [mem4];exact M3
  have ptr4 : get s4 0 + addr 0 = addr a.index := by
    rw [show get s4 0 = addr a.index from H4.arg ha 0 (by decide)];exact BitVec.add_zero _
  have read4 := H4.readWord he.indexFit (fun _ hp => Or.inl hp)
  refine register ha H4 (by decide) 10 (by decide) (by decide) (addr (a.pos*240)) rfl rfl ?_
    [⟨false,addr a.index,8⟩] (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr4,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr 0)) s4 = _
    rw [loadField _ _ _ _ _ (by rw [ptr4];exact read4.1),ptr4,read4.2,M4,he.selected]
  intro s5 H5 mem5 v5 keep5
  have M5 : s5.mem.read8 = m := by rw [mem5];exact M4
  refine register ha H5 (by decide) 12 (by decide) (by decide) (addr (row a a.pos)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (regOp .ADD (r 12) (r 2) (r 10)) s5 = _
    rw [addRegStep,show get s5 2 = addr a.rows from H5.arg ha 2 (by decide),v5,← BitVec.ofNat_add];rfl
  intro s6 H6 mem6 v6 keep6
  have M6 : s6.mem.read8 = m := by rw [mem6];exact M5
  have len : get s6 9 = addr (a.len-1) := by
    rw [keep6 _ (by decide) (by decide),keep5 _ (by decide) (by decide),
      keep4 _ (by decide) (by decide),keep3 _ (by decide) (by decide),v2]
  refine store ha H6 9 1 0 a.count _ he.countFit (fun _ hp => .inl hp) (by decide) rfl ?_ len _ ?_
  · rw [show get s6 1 = addr a.count from H6.arg ha 1 (by decide)];exact BitVec.add_zero _
  intro s7 H7 keep7 w7 frame7
  rw [show (addr (a.len-1)).toNat = a.len-1 from Nat.mod_eq_of_lt (by have := he.bound;omega)] at w7
  have f6 : Filled m a 0 s6.mem.read8 := by rw [M6];exact empty ..
  have f7 := f6.next he (by decide) w7 frame7
  have src7 : get s7 11 = addr (row a (a.len-1)) := by
    rw [keep7,keep6 _ (by decide) (by decide),keep5 _ (by decide) (by decide),v4]
  have dst7 := (keep7 12).trans v6
  refine copyWord ha he H7 0 (by decide) (by decide) rfl rfl src7 dst7 f7 _ ?_
  intro s9 H9 src9 dst9 f9
  refine copyWord ha he H9 1 (by decide) (by decide) rfl rfl src9 dst9 f9 _ ?_
  intro s11 H11 src11 dst11 f11
  refine copyWord ha he H11 2 (by decide) (by decide) rfl rfl src11 dst11 f11 _ ?_
  intro s13 H13 src13 dst13 f13
  refine copyWord ha he H13 3 (by decide) (by decide) rfl rfl src13 dst13 f13 _ ?_
  intro s15 H15 src15 dst15 f15
  refine copyWord ha he H15 4 (by decide) (by decide) rfl rfl src15 dst15 f15 _ ?_
  intro s17 H17 src17 dst17 f17
  refine copyWord ha he H17 5 (by decide) (by decide) rfl rfl src17 dst17 f17 _ ?_
  intro s19 H19 src19 dst19 f19
  refine copyWord ha he H19 6 (by decide) (by decide) rfl rfl src19 dst19 f19 _ ?_
  intro s21 H21 src21 dst21 f21
  refine copyWord ha he H21 7 (by decide) (by decide) rfl rfl src21 dst21 f21 _ ?_
  intro s23 H23 src23 dst23 f23
  refine copyWord ha he H23 8 (by decide) (by decide) rfl rfl src23 dst23 f23 _ ?_
  intro s25 H25 src25 dst25 f25
  refine copyWord ha he H25 9 (by decide) (by decide) rfl rfl src25 dst25 f25 _ ?_
  intro s27 H27 src27 dst27 f27
  refine copyWord ha he H27 10 (by decide) (by decide) rfl rfl src27 dst27 f27 _ ?_
  intro s29 H29 src29 dst29 f29
  refine copyWord ha he H29 11 (by decide) (by decide) rfl rfl src29 dst29 f29 _ ?_
  intro s31 H31 src31 dst31 f31
  refine copyWord ha he H31 12 (by decide) (by decide) rfl rfl src31 dst31 f31 _ ?_
  intro s33 H33 src33 dst33 f33
  refine copyWord ha he H33 13 (by decide) (by decide) rfl rfl src33 dst33 f33 _ ?_
  intro s35 H35 src35 dst35 f35
  refine copyWord ha he H35 14 (by decide) (by decide) rfl rfl src35 dst35 f35 _ ?_
  intro s37 H37 src37 dst37 f37
  refine copyWord ha he H37 15 (by decide) (by decide) rfl rfl src37 dst37 f37 _ ?_
  intro s39 H39 src39 dst39 f39
  refine copyWord ha he H39 16 (by decide) (by decide) rfl rfl src39 dst39 f39 _ ?_
  intro s41 H41 src41 dst41 f41
  refine copyWord ha he H41 17 (by decide) (by decide) rfl rfl src41 dst41 f41 _ ?_
  intro s43 H43 src43 dst43 f43
  refine copyWord ha he H43 18 (by decide) (by decide) rfl rfl src43 dst43 f43 _ ?_
  intro s45 H45 src45 dst45 f45
  refine copyWord ha he H45 19 (by decide) (by decide) rfl rfl src45 dst45 f45 _ ?_
  intro s47 H47 src47 dst47 f47
  refine copyWord ha he H47 20 (by decide) (by decide) rfl rfl src47 dst47 f47 _ ?_
  intro s49 H49 src49 dst49 f49
  refine copyWord ha he H49 21 (by decide) (by decide) rfl rfl src49 dst49 f49 _ ?_
  intro s51 H51 src51 dst51 f51
  refine copyWord ha he H51 22 (by decide) (by decide) rfl rfl src51 dst51 f51 _ ?_
  intro s53 H53 src53 dst53 f53
  refine copyWord ha he H53 23 (by decide) (by decide) rfl rfl src53 dst53 f53 _ ?_
  intro s55 H55 src55 dst55 f55
  refine copyWord ha he H55 24 (by decide) (by decide) rfl rfl src55 dst55 f55 _ ?_
  intro s57 H57 src57 dst57 f57
  refine copyWord ha he H57 25 (by decide) (by decide) rfl rfl src57 dst57 f57 _ ?_
  intro s59 H59 src59 dst59 f59
  refine copyWord ha he H59 26 (by decide) (by decide) rfl rfl src59 dst59 f59 _ ?_
  intro s61 H61 src61 dst61 f61
  refine copyWord ha he H61 27 (by decide) (by decide) rfl rfl src61 dst61 f61 _ ?_
  intro s63 H63 src63 dst63 f63
  refine copyWord ha he H63 28 (by decide) (by decide) rfl rfl src63 dst63 f63 _ ?_
  intro s65 H65 src65 dst65 f65
  refine copyWord ha he H65 29 (by decide) (by decide) rfl rfl src65 dst65 f65 _ ?_
  intro s67 H67 src67 dst67 f67
  exact done ha 67 0 (by decide) rfl rfl s67 H67.pc H67.running H67.sp H67.fp H67.saved H67.loaded
    ⟨f67.finish he,f67.frame⟩

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def allowedAccesses (a : Args) : List DataAccess :=
  [⟨false,addr a.count,8⟩,
   ⟨false,addr a.index,8⟩,
   ⟨true,addr a.count,8⟩,
   ⟨false,addr (src a 0),8⟩,
   ⟨true,addr (cell a 1),8⟩,
   ⟨false,addr (src a 1),8⟩,
   ⟨true,addr (cell a 2),8⟩,
   ⟨false,addr (src a 2),8⟩,
   ⟨true,addr (cell a 3),8⟩,
   ⟨false,addr (src a 3),8⟩,
   ⟨true,addr (cell a 4),8⟩,
   ⟨false,addr (src a 4),8⟩,
   ⟨true,addr (cell a 5),8⟩,
   ⟨false,addr (src a 5),8⟩,
   ⟨true,addr (cell a 6),8⟩,
   ⟨false,addr (src a 6),8⟩,
   ⟨true,addr (cell a 7),8⟩,
   ⟨false,addr (src a 7),8⟩,
   ⟨true,addr (cell a 8),8⟩,
   ⟨false,addr (src a 8),8⟩,
   ⟨true,addr (cell a 9),8⟩,
   ⟨false,addr (src a 9),8⟩,
   ⟨true,addr (cell a 10),8⟩,
   ⟨false,addr (src a 10),8⟩,
   ⟨true,addr (cell a 11),8⟩,
   ⟨false,addr (src a 11),8⟩,
   ⟨true,addr (cell a 12),8⟩,
   ⟨false,addr (src a 12),8⟩,
   ⟨true,addr (cell a 13),8⟩,
   ⟨false,addr (src a 13),8⟩,
   ⟨true,addr (cell a 14),8⟩,
   ⟨false,addr (src a 14),8⟩,
   ⟨true,addr (cell a 15),8⟩,
   ⟨false,addr (src a 15),8⟩,
   ⟨true,addr (cell a 16),8⟩,
   ⟨false,addr (src a 16),8⟩,
   ⟨true,addr (cell a 17),8⟩,
   ⟨false,addr (src a 17),8⟩,
   ⟨true,addr (cell a 18),8⟩,
   ⟨false,addr (src a 18),8⟩,
   ⟨true,addr (cell a 19),8⟩,
   ⟨false,addr (src a 19),8⟩,
   ⟨true,addr (cell a 20),8⟩,
   ⟨false,addr (src a 20),8⟩,
   ⟨true,addr (cell a 21),8⟩,
   ⟨false,addr (src a 21),8⟩,
   ⟨true,addr (cell a 22),8⟩,
   ⟨false,addr (src a 22),8⟩,
   ⟨true,addr (cell a 23),8⟩,
   ⟨false,addr (src a 23),8⟩,
   ⟨true,addr (cell a 24),8⟩,
   ⟨false,addr (src a 24),8⟩,
   ⟨true,addr (cell a 25),8⟩,
   ⟨false,addr (src a 25),8⟩,
   ⟨true,addr (cell a 26),8⟩,
   ⟨false,addr (src a 26),8⟩,
   ⟨true,addr (cell a 27),8⟩,
   ⟨false,addr (src a 27),8⟩,
   ⟨true,addr (cell a 28),8⟩,
   ⟨false,addr (src a 28),8⟩,
   ⟨true,addr (cell a 29),8⟩,
   ⟨false,addr (src a 29),8⟩,
   ⟨true,addr (cell a 30),8⟩]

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

  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact Or.inr (Or.inl (inside (off := 0) (w := false) (he.countFit) (by decide) hq))
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 0) (w := false) (he.indexFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 0) (w := true) (he.countFit) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 0 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 0 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 1 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 1 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 1 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 1 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 2 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 2 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 2 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 2 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 3 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 3 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 3 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 3 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 4 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 4 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 4 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 4 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 5 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 5 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 5 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 5 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 6 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 6 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 6 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 6 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 7 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 7 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 7 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 7 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 8 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 8 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 8 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 8 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 9 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 9 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 9 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 9 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 10 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 10 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 10 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 10 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 11 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 11 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 11 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 11 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 12 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 12 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 12 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 12 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 13 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 13 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 13 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 13 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 14 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 14 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 14 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 14 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 15 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 15 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 15 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 15 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 16 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 16 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 16 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 16 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 17 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 17 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 17 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 17 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 18 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 18 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 18 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 18 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 19 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 19 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 19 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 19 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 20 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 20 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 20 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 20 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 21 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 21 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 21 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 21 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 22 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 22 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 22 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 22 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 23 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 23 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 23 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 23 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 24 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 24 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 24 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 24 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 25 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 25 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 25 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 25 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 26 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 26 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 26 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 26 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 27 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 27 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 27 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 27 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 28 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 28 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 28 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 28 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 29 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 29 < 31)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact allowRead he (by decide : 29 < 30) (inside (off := 0) (w := false) (he.srcFit (by decide : 29 < 30)) (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact offsetWrite (by decide : 30 < 31) (inside (off := 0) (w := true) (he.wordFit (by decide : 30 < 31)) (by decide) hq)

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
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 69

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

abbrev ControlTrace := Lantern.Reference.NodeDropPeer.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, quiet, rd, wr, pcAt, hp.1, hp.2.2.2.2.2.1]



private def sampleArgs : Args := ⟨0x2000038,0x2000040,0x2000048,0,1⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000040 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 276 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.index)).write 1 (addr sampleArgs.count)).write 2 (addr sampleArgs.rows)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 276
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 276 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 276),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 276 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276))]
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
      change (0x2000040 ≤ q.toNat ∧ q.toNat < 0x2000040 + 8) ∨ (0x2000048 ≤ q.toNat ∧ q.toNat < 0x2000048 + 240) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 276 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨ (0x2000040 ≤ q.toNat ∧ q.toNat < 0x2000040 + 8) ∨ (0x2000048 ≤ q.toNat ∧ q.toNat < 0x2000048 + 240) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2000040 ≤ q.toNat ∧ q.toNat < 0x2000040 + 8) ∨ (0x2000048 ≤ q.toNat ∧ q.toNat < 0x2000048 + 240) at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_drop_peer
