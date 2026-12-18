import LanternProofs.NodeLayout
import LanternModels.ARM64.lantern_node_layoutImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_layout

open Lantern.Proofs.ARM64.lantern_seen_size (lsl lsr lslStep lsrStep)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeLayout
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subsRegStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 133 + 9 * responses a

abbrev codeWords := lantern_node_layout.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (if src = 31 then .xzr else r src) (.Offset (r base) off)

def instrs : Array Instr :=
  #[readField 9 1 0, readField 10 2 0, regOp .SUBS .xzr (r 10) (r 9), .bCond .CC 512,
    readField 12 0 40, immOp .ADD 12 12 95, .logicalImm .W64 .AND (r 12) (r 12) (-8), publish 12 2 168,
    movZ 9 6272, publish 9 2 64, publish 31 2 72, readField 10 0 0,
    movZ 11 248, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 80, publish 31 2 88,
    readField 10 0 8, movZ 11 48, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 96,
    publish 31 2 104, readField 10 0 16, movZ 11 96, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9),
    publish 9 2 120, publish 31 2 128, readField 10 0 24, movZ 11 240,
    .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 136, publish 31 2 144, readField 10 0 32,
    .dataProc3 .W64 .MADD (r 9) (r 10) (r 12) (r 9), publish 9 2 224, publish 31 2 232, readField 10 0 56,
    movZ 11 96, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 256, publish 31 2 264,
    readField 10 0 64, movZ 11 72, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 3592,
    publish 31 2 3600, readField 10 0 96, movZ 11 720, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9),
    publish 9 2 3664, publish 31 2 3672, readField 10 0 104, movZ 11 96,
    .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 4240, publish 31 2 4248, readField 10 0 112,
    movZ 11 136, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 152, movZ 10 1,
    publish 10 2 160, readField 10 0 48, immOp .ADD 10 10 31, .logicalImm .W64 .AND (r 10) (r 10) (-8),
    .addSubShift .W64 .ADD (r 11) (r 2) (r 9) .LSL 0, movZ 12 24, publish 10 11 0, publish 12 11 8,
    publish 31 11 16, .addSubShift .W64 .ADD (r 9) (r 9) (r 10) .LSL 0, publish 9 2 408, movZ 10 1,
    publish 10 2 416, readField 10 0 72, immOp .ADD 10 10 31, .logicalImm .W64 .AND (r 10) (r 10) (-8),
    .addSubShift .W64 .ADD (r 11) (r 2) (r 9) .LSL 0, publish 10 11 0, publish 12 11 8, publish 31 11 16,
    .addSubShift .W64 .ADD (r 9) (r 9) (r 10) .LSL 0, publish 9 2 464, movZ 10 1, publish 10 2 472,
    readField 10 0 80, movZ 11 104, .dataProc3 .W64 .MADD (r 10) (r 10) (r 11) .xzr, readField 11 0 88,
    .addSubShift .W64 .ADD (r 10) (r 10) (r 11) .LSL 3, immOp .ADD 10 10 64, .addSubShift .W64 .ADD (r 11) (r 2) (r 9) .LSL 0, publish 10 11 0,
    .addSubShift .W64 .ADD (r 9) (r 9) (r 10) .LSL 0, publish 9 2 5688, publish 31 2 5696, readField 10 0 120,
    movZ 11 88, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 5704, publish 31 2 5712,
    readField 10 0 128, movZ 11 200, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), publish 9 2 5720,
    publish 31 2 5728, readField 10 0 128, movZ 11 32, .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9),
    publish 9 2 5736, publish 31 2 5744, readField 10 0 128, movZ 11 48,
    .dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9), readField 12 0 144, immOp .ADD 12 12 39, .logicalImm .W64 .AND (r 12) (r 12) (-8),
    publish 12 2 5960, publish 9 2 5944, readField 10 0 136, publish 10 2 5952,
    .cbz .W64 false (r 10) 36, .addSubShift .W64 .ADD (r 11) (r 2) (r 9) .LSL 0, publish 31 11 0, publish 31 11 8,
    publish 31 11 16, publish 31 11 24, .addSubShift .W64 .ADD (r 9) (r 9) (r 12) .LSL 0, immOp .SUB 10 10 1,
    .b (-32), movZ 0 0, retInst, movZ 0 1,
    retInst]

theorem decoded (i : Fin 133) : decode (codeWords)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (codeWords).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 532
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 133} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by exact i.isLt⟩]
  have ix : i.val < (codeWords).size := by exact i.isLt
  simpa only [getElem!_pos (codeWords) i.val ix] using decoded i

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
      (s.setMem (s.mem.write64 (get s base + off) (if src = 31 then 0 else get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  by_cases hz : src = 31 <;> simp [hz,Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc] <;> rfl

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 532 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 532 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 133}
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
  filled : Filled m a n s.mem.read8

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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 133)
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


private theorem store (ok : need a ≤ a.extent) (ha : admitted e m a) (he : Entry m a) (h : Ready e m a n i s)
    (src base : Nat) (d : Nat) (filled : Filled m a n s.mem.read8) (hn : n < words a) (hi : i < 133) (fetchOp : (instrs)[i]! = publish src base (addr d))
    (ptr : get s base + addr d = addr (cell a n)) (val : (if src = 31 then (0 : BitVec 64) else get s src) = addr (field a n))
    (log : List Event)
    (next : ∀ t, Ready e m a (n+1) (i+1) t → (∀ j, get t j = get s j) → Filled m a (n+1) t.mem.read8 → Runs e m a t log) :
    Runs e m a s (wr e i (cell a n)::log) := by
  let v := addr (field a n)
  let post := s.mem.write64 (addr (cell a n)) v
  let t := (s.setMem post).advancePC
  have hf := cellFit he ok hn
  have dest : get s base + addr d = addr (cell a n) := by
    exact ptr
  have perm : s.mem.canWrite (get s base + addr d) 8 = true := by
    rw [dest]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (cellInside ok hn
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
    · exact codeAfterStore ha.1 hf v (fun q hq => ha.2.dataApart q (cellInside ok hn hq)) h.loaded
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
    · exact (filled.next (g := post.read8) he ok hn
        ⟨fieldBound he _,(readLE_write64 s.mem _ v hf).trans (Nat.mod_eq_of_lt (fieldBound he n))⟩
        (read8_write64_outside s.mem _ hf v))
  obtain ⟨f,walk,rest⟩ := next t ht (fun _ => rfl) ht.filled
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

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 133)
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

inductive Touch where
  | silent
  | required
  | size
  | room (k : NodeSize.Field)
  | write (i : Nat)

abbrev Row := Nat × Touch

def limit (r : Row) : Nat :=
  match r.2 with
  | .write i => i+1
  | _ => 0

def eventOf (e : Env) (a : Args) (r : Row) : Event :=
  match r.2 with
  | .silent => quiet e r.1
  | .required => rd e r.1 a.required 8
  | .size => rd e r.1 a.node 8
  | .room k => rd e r.1 (a.room+k.offset) 8
  | .write i => wr e r.1 (cell a i)

def front : List Row :=
  [(0,.required), (1,.size), (2,.silent), (3,.silent)]

def mainRows : List Row :=
  [(4,.room .requestBytes), (5,.silent), (6,.silent), (7,.write 0),
    (8,.silent), (9,.write 1), (10,.write 2), (11,.room .blocks),
    (12,.silent), (13,.silent), (14,.write 3), (15,.write 4),
    (16,.room .checkpoints), (17,.silent), (18,.silent), (19,.write 5),
    (20,.write 6), (21,.room .powBlocks), (22,.silent), (23,.silent),
    (24,.write 7), (25,.write 8), (26,.room .peers), (27,.silent),
    (28,.silent), (29,.write 9), (30,.write 10), (31,.room .streams),
    (32,.silent), (33,.write 11), (34,.write 12), (35,.room .messages),
    (36,.silent), (37,.silent), (38,.write 13), (39,.write 14),
    (40,.room .blobs), (41,.silent), (42,.silent), (43,.write 15),
    (44,.write 16), (45,.room .apiStreams), (46,.silent), (47,.silent),
    (48,.write 17), (49,.write 18), (50,.room .pool), (51,.silent),
    (52,.silent), (53,.write 19), (54,.write 20), (55,.room .proposers),
    (56,.silent), (57,.silent), (58,.write 21), (59,.silent),
    (60,.write 22), (61,.room .p2pOut), (62,.silent), (63,.silent),
    (64,.silent), (65,.silent), (66,.write 23), (67,.write 24),
    (68,.write 25), (69,.silent), (70,.write 26), (71,.silent),
    (72,.write 27), (73,.room .engineBytes), (74,.silent), (75,.silent),
    (76,.silent), (77,.write 28), (78,.write 29), (79,.write 30),
    (80,.silent), (81,.write 31), (82,.silent), (83,.write 32),
    (84,.room .dbSlots), (85,.silent), (86,.silent), (87,.room .dbRoots),
    (88,.silent), (89,.silent), (90,.silent), (91,.write 33),
    (92,.silent), (93,.write 34), (94,.write 35), (95,.room .eth1Blocks),
    (96,.silent), (97,.silent), (98,.write 36), (99,.write 37),
    (100,.room .eth1Deposits), (101,.silent), (102,.silent), (103,.write 38),
    (104,.write 39), (105,.room .eth1Deposits), (106,.silent), (107,.silent),
    (108,.write 40), (109,.write 41), (110,.room .eth1Deposits), (111,.silent),
    (112,.silent), (113,.room .responseBytes), (114,.silent), (115,.silent),
    (116,.write 42), (117,.write 43), (118,.room .responses), (119,.write 44)]

def lastRows : List Row :=
  [(120,.silent), (129,.silent), (130,.silent)]

def badRows : List Row :=
  [(131,.silent), (132,.silent)]

def roundRows (j : Nat) : List Row :=
  [(120,.silent), (121,.silent), (122,.write (45+j*4+0)), (123,.write (45+j*4+1)),
    (124,.write (45+j*4+2)), (125,.write (45+j*4+3)), (126,.silent), (127,.silent),
    (128,.silent)]

def rounds (j : Nat) : Nat → List Row
  | 0 => lastRows
  | n+1 => roundRows j ++ rounds (j+1) n

def route (a : Args) := front ++
  if a.extent < need a then badRows else mainRows ++ rounds 0 (responses a)

def path (e : Env) (a : Args) (j n : Nat) := (rounds j n).map (eventOf e a)
def bodyLog (e : Env) (a : Args) :=
  (mainRows ++ rounds 0 (responses a)).map (eventOf e a)
def footprint (e : Env) (a : Args) := (route a).map (eventOf e a)

private theorem initBounds : ∀ r ∈ front, limit r = 0 := by decide +kernel
private theorem badBounds : ∀ r ∈ badRows, limit r = 0 := by decide +kernel
private theorem mainBounds : ∀ r ∈ mainRows, limit r ≤ 45 := by decide +kernel

private theorem roundBounds {j n : Nat} (r : Row) (h : r ∈ rounds j n) : limit r ≤ 45+(j+n)*4 := by
  induction n generalizing j with
  | zero =>
    simp only [rounds,lastRows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact Nat.zero_le _
  | succ n ih =>
    rw [rounds,List.mem_append] at h
    rcases h with h|h
    · simp only [roundRows,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [limit] <;> omega
    · have := ih h
      omega

theorem permitted {a : Args} (r : Row) (h : r ∈ route a) :
    limit r = 0 ∨ (need a ≤ a.extent ∧ limit r ≤ words a) := by
  rw [route,List.mem_append] at h
  rcases h with h|h
  · exact Or.inl (initBounds _ h)
  split at h
  · exact Or.inl (badBounds _ h)
  right
  refine ⟨by omega,?_⟩
  rcases List.mem_append.mp h with h|h
  · exact Nat.le_trans (mainBounds _ h) (Nat.le_add_right ..)
  have := roundBounds r h
  unfold words;omega

theorem lengthBound (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    (footprint e a).length ≤ stepBound m a := by
  have len (j n : Nat) : (rounds j n).length = 3 + n*9 := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [rounds,List.length_append,ih,show (roundRows j).length = 9 by rfl]
      omega
  rw [footprint,List.length_map,route,List.length_append,show front.length = 4 by rfl]
  unfold stepBound
  split
  · rw [show badRows.length = 2 by rfl];omega
  · rw [List.length_append,len,show mainRows.length = 116 by rfl];omega

private theorem jump (ha : admitted e m a) (h : Ready e m a n i s)
    (hi : i < 133) (target : Nat)
    (step : e.prog.evalInst instrs[i]! s = s.setPC (pcAt e target))
    (nr : isReturn instrs[i]! = false) (nc : isCall instrs[i]! = false)
    (obs : event instrs[i]! s = quiet e i)
    (log : List Event) (next : ∀ t, Ready e m a n target t →
      (∀ b, get t b = get s b) → Runs e m a t log) :
    Runs e m a s (quiet e i :: log) := by
  let t := s.setPC (pcAt e target)
  have ht : Ready e m a n target t :=
    ⟨rfl,h.running,h.sp,h.fp,h.saved,h.loaded,h.args,h.read,h.write,h.filled⟩
  obtain ⟨f,wk,r⟩ := next t ht (fun _ => rfl)
  exact ⟨f,one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc nr nc step obs _ _ wk,r⟩

private theorem readInput (ha : admitted e m a) (h : Ready e m a n i s)
    (hi : i < 133) (dst b d p v : Nat) (lo : 9 ≤ dst) (up : dst ≤ 12)
    (op : instrs[i]! = readField dst b (addr d))
    (ptr : get s b + addr d = addr p) (fit : Fits p 8)
    (allow : ∀ q, Within p 8 q → Readable a q)
    (eq : u64At s.mem.read8 p = v)
    (log : List Event) (next : ∀ t, Ready e m a n (i+1) t →
      get t dst = addr v → (∀ b, b < 31 → b ≠ dst → get t b = get s b) → Runs e m a t log) :
    Runs e m a s (rd e i p 8 :: log) := by
  have r := h.readWord fit allow
  refine register ha h hi dst lo up (addr v) ?_ ?_ ?_
    [⟨false,addr p,8⟩] ?_ log (fun t ht _ u _ keep => next t ht u keep)
  all_goals rw [op]
  · rfl
  · rfl
  · rw [loadField _ _ _ _ _ (by rw [ptr];exact r.1),ptr,r.2,eq]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩

private theorem readRoom (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    (h : Ready e m a n i s) (hi : i < 133) (hn : n ≤ 45) (dst : Nat) (k : NodeSize.Field)
    (lo : 9 ≤ dst) (up : dst ≤ 12) (op : instrs[i]! = readField dst 0 (addr k.offset))
    (log : List Event) (next : ∀ t, Ready e m a n (i+1) t →
      get t dst = addr (a.r k).toNat → (∀ b, b < 31 → b ≠ dst → get t b = get s b) → Runs e m a t log) :
    Runs e m a s (rd e i (a.room+k.offset) 8 :: log) := by
  have hd : k.offset+8 ≤ 152 := NodeSize.fieldFits k
  refine readInput ha h hi dst 0 k.offset _ _ lo up op ?_ ?_ ?_
    (roomRead he h.filled ok (Nat.le_trans hn (Nat.le_add_right ..)) k) log next
  · rw [show get s 0 = addr a.room from h.arg ha 0 (by decide)]
    exact (BitVec.ofNat_add ..).symm
  · have := he.roomFit;unfold Fits at *;omega
  · intro q hq;left;unfold Within at *;omega

private theorem maddStep (p : Program) (s : State) (x z : Nat) :
    p.evalInst (.dataProc3 .W64 .MADD (r 9) (r x) (r z) (r 9)) s =
      (put s 9 (get s 9 + get s x * get s z)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg] <;> rfl

private theorem incStep (p : Program) (s : State) (x : Nat) (d : BitVec 12) :
    p.evalInst (immOp .ADD x x d) s = (put s x (get s x + d.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,addWithCarry64_false_res] <;> rfl

private theorem skewStep (p : Program) (s : State) :
    p.evalInst (.addSubShift .W64 .ADD (r 10) (r 10) (r 11) .LSL 3) s =
      (put s 10 (get s 10 + (get s 11 <<< (3:Nat)))).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,shiftVal,shift64,addWithCarry64_false_res] <;> rfl

private theorem decStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 10 10 1) s = (put s 10 (get s 10 - 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg]
  exact congrArg (fun v => (put s 10 v).advancePC) (subResult (get s 10) 1)

theorem zeroBranch (p : Program) (s : State) (nz : Bool) (reg : Nat) (disp : BitVec 64)
    (take : Bool) (hc : ((s.readReg64 (r reg) != 0) == nz) = take) :
    p.evalInst (.cbz .W64 nz (r reg) disp) s =
      s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> cases nz <;> simp_all [Program.evalInst, execInstWithSvc,
    State.readReg, State.advancePC, State.setPC, beq_iff_eq, bne_iff_ne]

theorem condBranch (p : Program) (s : State) (cc : CondCode) (disp : BitVec 64)
    (take : Bool) (hc : ConditionHolds cc s.pstate = take) :
    p.evalInst (.bCond cc disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, hc]


private theorem counter (a : Args) (j n : Nat) (eq : j+n = responses a) : n < 2^64 := by
  have h : responses a < 2^64 := (a.r .responses).toBitVec.isLt
  omega

private theorem repeatStores (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    (j n : Nat) (eq : j+n = responses a)
    (H : Ready e m a (45+j*4) 120 s)
    (ptr : get s 9 = addr (responseAt a j)) (cnt : get s 10 = addr n)
    (stride : get s 12 = addr (NodeSize.responseStride a.r)) :
    Runs e m a s (path e a j n) := by
  induction n generalizing j s with
  | zero =>
    refine jump ha H (by decide) 129 ?_ rfl rfl (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩) _ ?_
    · change e.prog.evalInst (.cbz .W64 false (r 10) 36) s = _
      rw [zeroBranch _ _ _ _ _ true (by change ((get s 10 != 0) == false) = true;rw [cnt];rfl)]
      change s.setPC (s.pc+36) = _
      rw [H.pc,pcAt,BitVec.add_assoc];rfl
    intro u h _
    have hf : Filled m a (words a) u.mem.read8 := by
      rw [words,← eq];exact h.filled
    exact done ha 129 0 (by decide) rfl rfl u h.pc h.running h.sp h.fp h.saved h.loaded (hf.finish ok)
  | succ n ih =>
    have room : j < responses a := by omega
    have nz : get s 10 ≠ 0 := by
      rw [cnt]
      intro hn
      have h := congrArg BitVec.toNat hn
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (counter a _ _ eq)] at h
      exact Nat.succ_ne_zero n h
    refine jump ha H (by decide) 121 ?_ rfl rfl (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩) _ ?_
    · change e.prog.evalInst (.cbz .W64 false (r 10) 36) s = _
      rw [zeroBranch _ _ _ _ _ false (by change ((get s 10 != 0) == false) = false;simp;exact nz)]
      change s.setPC (s.pc+4) = _
      rw [H.pc,pcAt,BitVec.add_assoc];rfl
    intro s1 H1 K1
    refine register ha H1 (by decide) 11 (by decide) (by decide) (addr (a.node+responseAt a j))
      rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) _ ?_
    · change e.prog.evalInst (regOp .ADD (r 11) (r 2) (r 9)) s1 = _
      rw [addRegStep,show get s1 2 = addr a.node from H1.arg ha 2 (by decide),K1,ptr,← BitVec.ofNat_add]
    intro s2 H2 _ V2 _ K2
    refine store ok ha he H2 31 11 0 H2.filled (respIndex room (by decide : 0 < 4))
      (by decide) rfl ?_ ?_ _ ?_
    · rw [V2,← BitVec.ofNat_add]
      change addr (a.node + responseAt a j + 0) = addr (cell a (45+j * 4+0))
      rw [cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [fieldResp _ (by omega)];rfl
    intro s3 H3 K3 _
    refine store ok ha he H3 31 11 8 H3.filled (respIndex room (by decide : 1 < 4))
      (by decide) rfl ?_ ?_ _ ?_
    · rw [K3,V2,← BitVec.ofNat_add]
      change addr (a.node + responseAt a j + 8) = addr (cell a (45+j * 4+1))
      rw [cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [fieldResp _ (by omega)];rfl
    intro s4 H4 K4 _
    refine store ok ha he H4 31 11 16 H4.filled (respIndex room (by decide : 2 < 4))
      (by decide) rfl ?_ ?_ _ ?_
    · rw [K4,K3,V2,← BitVec.ofNat_add]
      change addr (a.node + responseAt a j + 16) = addr (cell a (45+j * 4+2))
      rw [cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [fieldResp _ (by omega)];rfl
    intro s5 H5 K5 _
    refine store ok ha he H5 31 11 24 H5.filled (respIndex room (by decide : 3 < 4))
      (by decide) rfl ?_ ?_ _ ?_
    · rw [K5,K4,K3,V2,← BitVec.ofNat_add]
      change addr (a.node + responseAt a j + 24) = addr (cell a (45+j * 4+3))
      rw [cell,respOffset _ _ _ (by decide),Nat.add_assoc]
    · rw [fieldResp _ (by omega)];rfl
    intro s6 H6 K6 _
    refine register ha H6 (by decide) 9 (by decide) (by decide) (addr (responseAt a (j+1)))
      rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) _ ?_
    · change e.prog.evalInst (regOp .ADD (r 9) (r 9) (r 12)) s6 = _
      rw [addRegStep,K6,K6,K5,K5,K4,K4,K3,K3,K2 9 (by decide) (by decide),
        K2 12 (by decide) (by decide),K1,K1,ptr,stride,← BitVec.ofNat_add,respNext]
    intro s7 H7 _ V7 _ K7
    refine register ha H7 (by decide) 10 (by decide) (by decide) (addr n)
      rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) _ ?_
    · change e.prog.evalInst (immOp .SUB 10 10 1) s7 = _
      rw [decStep,K7 10 (by decide) (by decide),K6,K5,K4,K3,K2 10 (by decide) (by decide),K1,cnt]
      rw [show addr (n+1) = addr n + 1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
    intro s8 H8 _ V8 _ K8
    refine jump ha H8 (by decide) 120 ?_ rfl rfl (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) _ ?_
    · change s8.setPC (s8.pc+(-32#64)) = _
      rw [H8.pc,pcAt,BitVec.add_assoc];rfl
    intro s9 H9 K9
    refine ih (s := s9) (j+1) (by omega) ?_ ?_ ?_ ?_
    · rw [show 45+(j+1)*4 = 45+j*4+4 by omega]
      exact H9
    · rw [K9,K8 9 (by decide) (by decide),V7]
    · rw [K9,V8]
    · rw [K9,K8 12 (by decide) (by decide),K7 12 (by decide) (by decide),K6,K5,K4,K3,
        K2 12 (by decide) (by decide),K1,stride]

private theorem mulStep (p : Program) (s : State) :
    p.evalInst (.dataProc3 .W64 .MADD (r 10) (r 10) (r 11) .xzr) s =
      (put s 10 (get s 10 * get s 11)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg64,State.writeReg,Lantern.Proofs.ARM64.lantern_app_store_slot.get]

private theorem rootScale (n : Nat) : addr n <<< (3:Nat) = addr (n*8) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact (BitVec.ofNat_mul ..).symm

private theorem block108 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s108 : State} (H108 : Ready e m a 40 108 s108)
    (R108_9 : get s108 9 = (addr (pos a 16)))
    : Runs e m a s108 ((bodyLog e a).drop 104) := by
  refine store ok ha he H108 9 2 5736 H108.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s108 2 = addr a.node from H108.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R108_9
  intro s109 H109 K109 _
  have R109_9 := (K109 9).trans R108_9
  refine store ok ha he H109 31 2 5744 H109.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s109 2 = addr a.node from H109.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s110 H110 K110 _
  have R110_9 := (K110 9).trans R109_9
  refine readRoom ha he ok H110 (by decide) (by decide) 10 .eth1Deposits (by decide) (by decide) rfl _ ?_
  intro s111 H111 R111_10 K111
  have R111_9 := (K111 9 (by decide) (by decide)).trans R110_9
  refine register ha H111 (by decide) 11 (by decide) (by decide) (addr 48)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H111.pc,H111.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 48) s111 = _
    exact movZStep ..
  intro s112 H112 _ R112_11 _ K112
  have R112_9 := (K112 9 (by decide) (by decide)).trans R111_9
  have R112_10 := (K112 10 (by decide) (by decide)).trans R111_10
  refine register ha H112 (by decide) 9 (by decide) (by decide) (addr (pos a 17))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H112.pc,H112.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s112 = _
    rw [maddStep,R112_9,R112_10,R112_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s113 H113 _ R113_9 _ K113
  refine readRoom ha he ok H113 (by decide) (by decide) 12 .responseBytes (by decide) (by decide) rfl _ ?_
  intro s114 H114 R114_12 K114
  have R114_9 := (K114 9 (by decide) (by decide)).trans R113_9
  refine register ha H114 (by decide) 12 (by decide) (by decide) ((addr (a.r .responseBytes).toNat) + addr 39)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H114.pc,H114.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 12 12 39) s114 = _
    rw [incStep,R114_12] <;> rfl
  intro s115 H115 _ R115_12 _ K115
  have R115_9 := (K115 9 (by decide) (by decide)).trans R114_9
  refine register ha H115 (by decide) 12 (by decide) (by decide) (addr (NodeSize.responseStride a.r))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H115.pc,H115.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.logicalImm .W64 .AND (r 12) (r 12) (-8)) s115 = _
    change (put s115 12 (get s115 12 &&& (-8#64))).advancePC = _
    rw [R115_12]
    exact congrArg (fun v => (put s115 12 v).advancePC) (responseWord a)
  intro s116 H116 _ R116_12 _ K116
  have R116_9 := (K116 9 (by decide) (by decide)).trans R115_9
  refine store ok ha he H116 12 2 5960 H116.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s116 2 = addr a.node from H116.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R116_12
  intro s117 H117 K117 _
  have R117_9 := (K117 9).trans R116_9
  have R117_12 := (K117 12).trans R116_12
  refine store ok ha he H117 9 2 5944 H117.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s117 2 = addr a.node from H117.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R117_9
  intro s118 H118 K118 _
  have R118_9 := (K118 9).trans R117_9
  have R118_12 := (K118 12).trans R117_12
  refine readRoom ha he ok H118 (by decide) (by decide) 10 .responses (by decide) (by decide) rfl _ ?_
  intro s119 H119 R119_10 K119
  have R119_9 := (K119 9 (by decide) (by decide)).trans R118_9
  have R119_12 := (K119 12 (by decide) (by decide)).trans R118_12
  refine store ok ha he H119 10 2 5952 H119.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s119 2 = addr a.node from H119.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R119_10
  intro s120 H120 K120 _
  have R120_9 := (K120 9).trans R119_9
  have R120_10 := (K120 10).trans R119_10
  have R120_12 := (K120 12).trans R119_12
  exact repeatStores ha he ok 0 (responses a) (Nat.zero_add _) H120
    (by rw [responseAt,Nat.zero_mul,Nat.add_zero];exact R120_9) R120_10 R120_12

private theorem block93 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s93 : State} (H93 : Ready e m a 34 93 s93)
    (R93_9 : get s93 9 = (addr (pos a 13)))
    : Runs e m a s93 ((bodyLog e a).drop 89) := by
  refine store ok ha he H93 9 2 5688 H93.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s93 2 = addr a.node from H93.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R93_9
  intro s94 H94 K94 _
  have R94_9 := (K94 9).trans R93_9
  refine store ok ha he H94 31 2 5696 H94.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s94 2 = addr a.node from H94.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s95 H95 K95 _
  have R95_9 := (K95 9).trans R94_9
  refine readRoom ha he ok H95 (by decide) (by decide) 10 .eth1Blocks (by decide) (by decide) rfl _ ?_
  intro s96 H96 R96_10 K96
  have R96_9 := (K96 9 (by decide) (by decide)).trans R95_9
  refine register ha H96 (by decide) 11 (by decide) (by decide) (addr 88)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H96.pc,H96.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 88) s96 = _
    exact movZStep ..
  intro s97 H97 _ R97_11 _ K97
  have R97_9 := (K97 9 (by decide) (by decide)).trans R96_9
  have R97_10 := (K97 10 (by decide) (by decide)).trans R96_10
  refine register ha H97 (by decide) 9 (by decide) (by decide) (addr (pos a 14))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H97.pc,H97.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s97 = _
    rw [maddStep,R97_9,R97_10,R97_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s98 H98 _ R98_9 _ K98
  refine store ok ha he H98 9 2 5704 H98.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s98 2 = addr a.node from H98.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R98_9
  intro s99 H99 K99 _
  have R99_9 := (K99 9).trans R98_9
  refine store ok ha he H99 31 2 5712 H99.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s99 2 = addr a.node from H99.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s100 H100 K100 _
  have R100_9 := (K100 9).trans R99_9
  refine readRoom ha he ok H100 (by decide) (by decide) 10 .eth1Deposits (by decide) (by decide) rfl _ ?_
  intro s101 H101 R101_10 K101
  have R101_9 := (K101 9 (by decide) (by decide)).trans R100_9
  refine register ha H101 (by decide) 11 (by decide) (by decide) (addr 200)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H101.pc,H101.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 200) s101 = _
    exact movZStep ..
  intro s102 H102 _ R102_11 _ K102
  have R102_9 := (K102 9 (by decide) (by decide)).trans R101_9
  have R102_10 := (K102 10 (by decide) (by decide)).trans R101_10
  refine register ha H102 (by decide) 9 (by decide) (by decide) (addr (pos a 15))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H102.pc,H102.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s102 = _
    rw [maddStep,R102_9,R102_10,R102_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s103 H103 _ R103_9 _ K103
  refine store ok ha he H103 9 2 5720 H103.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s103 2 = addr a.node from H103.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R103_9
  intro s104 H104 K104 _
  have R104_9 := (K104 9).trans R103_9
  refine store ok ha he H104 31 2 5728 H104.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s104 2 = addr a.node from H104.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s105 H105 K105 _
  have R105_9 := (K105 9).trans R104_9
  refine readRoom ha he ok H105 (by decide) (by decide) 10 .eth1Deposits (by decide) (by decide) rfl _ ?_
  intro s106 H106 R106_10 K106
  have R106_9 := (K106 9 (by decide) (by decide)).trans R105_9
  refine register ha H106 (by decide) 11 (by decide) (by decide) (addr 32)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H106.pc,H106.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 32) s106 = _
    exact movZStep ..
  intro s107 H107 _ R107_11 _ K107
  have R107_9 := (K107 9 (by decide) (by decide)).trans R106_9
  have R107_10 := (K107 10 (by decide) (by decide)).trans R106_10
  refine register ha H107 (by decide) 9 (by decide) (by decide) (addr (pos a 16))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H107.pc,H107.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s107 = _
    rw [maddStep,R107_9,R107_10,R107_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s108 H108 _ R108_9 _ K108
  exact block108 ha he ok H108 R108_9

private theorem block81 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s81 : State} (H81 : Ready e m a 31 81 s81)
    (R81_9 : get s81 9 = (addr (pos a 12)))
    : Runs e m a s81 ((bodyLog e a).drop 77) := by
  refine store ok ha he H81 9 2 464 H81.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s81 2 = addr a.node from H81.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R81_9
  intro s82 H82 K82 _
  have R82_9 := (K82 9).trans R81_9
  refine register ha H82 (by decide) 10 (by decide) (by decide) (addr 1)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H82.pc,H82.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 10 1) s82 = _
    exact movZStep ..
  intro s83 H83 _ R83_10 _ K83
  have R83_9 := (K83 9 (by decide) (by decide)).trans R82_9
  refine store ok ha he H83 10 2 472 H83.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s83 2 = addr a.node from H83.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R83_10
  intro s84 H84 K84 _
  have R84_9 := (K84 9).trans R83_9
  refine readRoom ha he ok H84 (by decide) (by decide) 10 .dbSlots (by decide) (by decide) rfl _ ?_
  intro s85 H85 R85_10 K85
  have R85_9 := (K85 9 (by decide) (by decide)).trans R84_9
  refine register ha H85 (by decide) 11 (by decide) (by decide) (addr 104)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H85.pc,H85.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 104) s85 = _
    exact movZStep ..
  intro s86 H86 _ R86_11 _ K86
  have R86_9 := (K86 9 (by decide) (by decide)).trans R85_9
  have R86_10 := (K86 10 (by decide) (by decide)).trans R85_10
  refine register ha H86 (by decide) 10 (by decide) (by decide) (addr ((a.r .dbSlots).toNat * 104))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H86.pc,H86.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 10) (r 10) (r 11) .xzr) s86 = _
    rw [mulStep,R86_10,R86_11,← BitVec.ofNat_mul]
  intro s87 H87 _ R87_10 _ K87
  have R87_9 := (K87 9 (by decide) (by decide)).trans R86_9
  refine readRoom ha he ok H87 (by decide) (by decide) 11 .dbRoots (by decide) (by decide) rfl _ ?_
  intro s88 H88 R88_11 K88
  have R88_9 := (K88 9 (by decide) (by decide)).trans R87_9
  have R88_10 := (K88 10 (by decide) (by decide)).trans R87_10
  refine register ha H88 (by decide) 10 (by decide) (by decide) (addr ((a.r .dbRoots).toNat * 8 + (a.r .dbSlots).toNat * 104))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubShift .W64 .ADD (r 10) (r 10) (r 11) .LSL 3) s88 = _
    rw [skewStep,R88_10,R88_11,rootScale,BitVec.add_comm,← BitVec.ofNat_add]
  intro s89 H89 _ R89_10 _ K89
  have R89_9 := (K89 9 (by decide) (by decide)).trans R88_9
  refine register ha H89 (by decide) 10 (by decide) (by decide) (addr (width a 12))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H89.pc,H89.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 10 10 64) s89 = _
    rw [incStep,R89_10]
    change (put s89 10 ((addr ((a.r .dbRoots).toNat * 8 + (a.r .dbSlots).toNat * 104)) + addr 64)).advancePC = _
    rw [← BitVec.ofNat_add];rfl
  intro s90 H90 _ R90_10 _ K90
  have R90_9 := (K90 9 (by decide) (by decide)).trans R89_9
  refine register ha H90 (by decide) 11 (by decide) (by decide) (addr (a.node + pos a 12))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H90.pc,H90.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 2) (r 9) .LSL 0) s90 = _
    rw [addRegStep,show get s90 2 = addr a.node from H90.arg ha 2 (by decide),R90_9,← BitVec.ofNat_add]
  intro s91 H91 _ R91_11 _ K91
  have R91_9 := (K91 9 (by decide) (by decide)).trans R90_9
  have R91_10 := (K91 10 (by decide) (by decide)).trans R90_10
  refine store ok ha he H91 10 11 0 H91.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [R91_11,← BitVec.ofNat_add,Nat.add_assoc]
    rfl
  · exact R91_10
  intro s92 H92 K92 _
  have R92_9 := (K92 9).trans R91_9
  have R92_10 := (K92 10).trans R91_10
  refine register ha H92 (by decide) 9 (by decide) (by decide) (addr (pos a 13))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H92.pc,H92.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubShift .W64 .ADD (r 9) (r 9) (r 10) .LSL 0) s92 = _
    rw [addRegStep,R92_9,R92_10,← BitVec.ofNat_add];rfl
  intro s93 H93 _ R93_9 _ K93
  exact block93 ha he ok H93 R93_9

private theorem block70 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s70 : State} (H70 : Ready e m a 26 70 s70)
    (R70_9 : get s70 9 = (addr (pos a 11)))
    (R70_12 : get s70 12 = (addr 24))
    : Runs e m a s70 ((bodyLog e a).drop 66) := by
  refine store ok ha he H70 9 2 408 H70.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s70 2 = addr a.node from H70.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R70_9
  intro s71 H71 K71 _
  have R71_9 := (K71 9).trans R70_9
  have R71_12 := (K71 12).trans R70_12
  refine register ha H71 (by decide) 10 (by decide) (by decide) (addr 1)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H71.pc,H71.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 10 1) s71 = _
    exact movZStep ..
  intro s72 H72 _ R72_10 _ K72
  have R72_9 := (K72 9 (by decide) (by decide)).trans R71_9
  have R72_12 := (K72 12 (by decide) (by decide)).trans R71_12
  refine store ok ha he H72 10 2 416 H72.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s72 2 = addr a.node from H72.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R72_10
  intro s73 H73 K73 _
  have R73_9 := (K73 9).trans R72_9
  have R73_12 := (K73 12).trans R72_12
  refine readRoom ha he ok H73 (by decide) (by decide) 10 .engineBytes (by decide) (by decide) rfl _ ?_
  intro s74 H74 R74_10 K74
  have R74_9 := (K74 9 (by decide) (by decide)).trans R73_9
  have R74_12 := (K74 12 (by decide) (by decide)).trans R73_12
  refine register ha H74 (by decide) 10 (by decide) (by decide) ((addr (a.r .engineBytes).toNat) + addr 31)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H74.pc,H74.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 10 10 31) s74 = _
    rw [incStep,R74_10] <;> rfl
  intro s75 H75 _ R75_10 _ K75
  have R75_9 := (K75 9 (by decide) (by decide)).trans R74_9
  have R75_12 := (K75 12 (by decide) (by decide)).trans R74_12
  refine register ha H75 (by decide) 10 (by decide) (by decide) (addr (width a 11))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H75.pc,H75.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.logicalImm .W64 .AND (r 10) (r 10) (-8)) s75 = _
    change (put s75 10 (get s75 10 &&& (-8#64))).advancePC = _
    rw [R75_10]
    exact congrArg (fun v => (put s75 10 v).advancePC) (listWord (a.r .engineBytes).toNat)
  intro s76 H76 _ R76_10 _ K76
  have R76_9 := (K76 9 (by decide) (by decide)).trans R75_9
  have R76_12 := (K76 12 (by decide) (by decide)).trans R75_12
  refine register ha H76 (by decide) 11 (by decide) (by decide) (addr (a.node + pos a 11))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 2) (r 9) .LSL 0) s76 = _
    rw [addRegStep,show get s76 2 = addr a.node from H76.arg ha 2 (by decide),R76_9,← BitVec.ofNat_add]
  intro s77 H77 _ R77_11 _ K77
  have R77_9 := (K77 9 (by decide) (by decide)).trans R76_9
  have R77_10 := (K77 10 (by decide) (by decide)).trans R76_10
  have R77_12 := (K77 12 (by decide) (by decide)).trans R76_12
  refine store ok ha he H77 10 11 0 H77.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [R77_11,← BitVec.ofNat_add,Nat.add_assoc]
    rfl
  · exact R77_10
  intro s78 H78 K78 _
  have R78_9 := (K78 9).trans R77_9
  have R78_10 := (K78 10).trans R77_10
  have R78_11 := (K78 11).trans R77_11
  have R78_12 := (K78 12).trans R77_12
  refine store ok ha he H78 12 11 8 H78.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [R78_11,← BitVec.ofNat_add,Nat.add_assoc]
    rfl
  · exact R78_12
  intro s79 H79 K79 _
  have R79_9 := (K79 9).trans R78_9
  have R79_10 := (K79 10).trans R78_10
  have R79_11 := (K79 11).trans R78_11
  refine store ok ha he H79 31 11 16 H79.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [R79_11,← BitVec.ofNat_add,Nat.add_assoc]
    rfl
  · rfl
  intro s80 H80 K80 _
  have R80_9 := (K80 9).trans R79_9
  have R80_10 := (K80 10).trans R79_10
  refine register ha H80 (by decide) 9 (by decide) (by decide) (addr (pos a 12))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubShift .W64 .ADD (r 9) (r 9) (r 10) .LSL 0) s80 = _
    rw [addRegStep,R80_9,R80_10,← BitVec.ofNat_add];rfl
  intro s81 H81 _ R81_9 _ K81
  exact block81 ha he ok H81 R81_9

private theorem block59 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s59 : State} (H59 : Ready e m a 22 59 s59)
    (R59_9 : get s59 9 = (addr (pos a 10)))
    : Runs e m a s59 ((bodyLog e a).drop 55) := by
  refine register ha H59 (by decide) 10 (by decide) (by decide) (addr 1)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H59.pc,H59.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 10 1) s59 = _
    exact movZStep ..
  intro s60 H60 _ R60_10 _ K60
  have R60_9 := (K60 9 (by decide) (by decide)).trans R59_9
  refine store ok ha he H60 10 2 160 H60.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s60 2 = addr a.node from H60.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R60_10
  intro s61 H61 K61 _
  have R61_9 := (K61 9).trans R60_9
  refine readRoom ha he ok H61 (by decide) (by decide) 10 .p2pOut (by decide) (by decide) rfl _ ?_
  intro s62 H62 R62_10 K62
  have R62_9 := (K62 9 (by decide) (by decide)).trans R61_9
  refine register ha H62 (by decide) 10 (by decide) (by decide) ((addr (a.r .p2pOut).toNat) + addr 31)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 10 10 31) s62 = _
    rw [incStep,R62_10] <;> rfl
  intro s63 H63 _ R63_10 _ K63
  have R63_9 := (K63 9 (by decide) (by decide)).trans R62_9
  refine register ha H63 (by decide) 10 (by decide) (by decide) (addr (width a 10))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H63.pc,H63.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.logicalImm .W64 .AND (r 10) (r 10) (-8)) s63 = _
    change (put s63 10 (get s63 10 &&& (-8#64))).advancePC = _
    rw [R63_10]
    exact congrArg (fun v => (put s63 10 v).advancePC) (listWord (a.r .p2pOut).toNat)
  intro s64 H64 _ R64_10 _ K64
  have R64_9 := (K64 9 (by decide) (by decide)).trans R63_9
  refine register ha H64 (by decide) 11 (by decide) (by decide) (addr (a.node + pos a 10))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubShift .W64 .ADD (r 11) (r 2) (r 9) .LSL 0) s64 = _
    rw [addRegStep,show get s64 2 = addr a.node from H64.arg ha 2 (by decide),R64_9,← BitVec.ofNat_add]
  intro s65 H65 _ R65_11 _ K65
  have R65_9 := (K65 9 (by decide) (by decide)).trans R64_9
  have R65_10 := (K65 10 (by decide) (by decide)).trans R64_10
  refine register ha H65 (by decide) 12 (by decide) (by decide) (addr 24)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H65.pc,H65.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 12 24) s65 = _
    exact movZStep ..
  intro s66 H66 _ R66_12 _ K66
  have R66_9 := (K66 9 (by decide) (by decide)).trans R65_9
  have R66_10 := (K66 10 (by decide) (by decide)).trans R65_10
  have R66_11 := (K66 11 (by decide) (by decide)).trans R65_11
  refine store ok ha he H66 10 11 0 H66.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [R66_11,← BitVec.ofNat_add,Nat.add_assoc]
    rfl
  · exact R66_10
  intro s67 H67 K67 _
  have R67_9 := (K67 9).trans R66_9
  have R67_10 := (K67 10).trans R66_10
  have R67_11 := (K67 11).trans R66_11
  have R67_12 := (K67 12).trans R66_12
  refine store ok ha he H67 12 11 8 H67.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [R67_11,← BitVec.ofNat_add,Nat.add_assoc]
    rfl
  · exact R67_12
  intro s68 H68 K68 _
  have R68_9 := (K68 9).trans R67_9
  have R68_10 := (K68 10).trans R67_10
  have R68_11 := (K68 11).trans R67_11
  have R68_12 := (K68 12).trans R67_12
  refine store ok ha he H68 31 11 16 H68.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [R68_11,← BitVec.ofNat_add,Nat.add_assoc]
    rfl
  · rfl
  intro s69 H69 K69 _
  have R69_9 := (K69 9).trans R68_9
  have R69_10 := (K69 10).trans R68_10
  have R69_12 := (K69 12).trans R68_12
  refine register ha H69 (by decide) 9 (by decide) (by decide) (addr (pos a 11))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H69.pc,H69.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.addSubShift .W64 .ADD (r 9) (r 9) (r 10) .LSL 0) s69 = _
    rw [addRegStep,R69_9,R69_10,← BitVec.ofNat_add];rfl
  intro s70 H70 _ R70_9 _ K70
  have R70_12 := (K70 12 (by decide) (by decide)).trans R69_12
  exact block70 ha he ok H70 R70_9 R70_12

private theorem block49 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s49 : State} (H49 : Ready e m a 18 49 s49)
    (R49_9 : get s49 9 = (addr (pos a 8)))
    : Runs e m a s49 ((bodyLog e a).drop 45) := by
  refine store ok ha he H49 31 2 3672 H49.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s49 2 = addr a.node from H49.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s50 H50 K50 _
  have R50_9 := (K50 9).trans R49_9
  refine readRoom ha he ok H50 (by decide) (by decide) 10 .pool (by decide) (by decide) rfl _ ?_
  intro s51 H51 R51_10 K51
  have R51_9 := (K51 9 (by decide) (by decide)).trans R50_9
  refine register ha H51 (by decide) 11 (by decide) (by decide) (addr 96)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H51.pc,H51.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 96) s51 = _
    exact movZStep ..
  intro s52 H52 _ R52_11 _ K52
  have R52_9 := (K52 9 (by decide) (by decide)).trans R51_9
  have R52_10 := (K52 10 (by decide) (by decide)).trans R51_10
  refine register ha H52 (by decide) 9 (by decide) (by decide) (addr (pos a 9))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H52.pc,H52.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s52 = _
    rw [maddStep,R52_9,R52_10,R52_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s53 H53 _ R53_9 _ K53
  refine store ok ha he H53 9 2 4240 H53.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s53 2 = addr a.node from H53.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R53_9
  intro s54 H54 K54 _
  have R54_9 := (K54 9).trans R53_9
  refine store ok ha he H54 31 2 4248 H54.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s54 2 = addr a.node from H54.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s55 H55 K55 _
  have R55_9 := (K55 9).trans R54_9
  refine readRoom ha he ok H55 (by decide) (by decide) 10 .proposers (by decide) (by decide) rfl _ ?_
  intro s56 H56 R56_10 K56
  have R56_9 := (K56 9 (by decide) (by decide)).trans R55_9
  refine register ha H56 (by decide) 11 (by decide) (by decide) (addr 136)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H56.pc,H56.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 136) s56 = _
    exact movZStep ..
  intro s57 H57 _ R57_11 _ K57
  have R57_9 := (K57 9 (by decide) (by decide)).trans R56_9
  have R57_10 := (K57 10 (by decide) (by decide)).trans R56_10
  refine register ha H57 (by decide) 9 (by decide) (by decide) (addr (pos a 10))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H57.pc,H57.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s57 = _
    rw [maddStep,R57_9,R57_10,R57_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s58 H58 _ R58_9 _ K58
  refine store ok ha he H58 9 2 152 H58.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s58 2 = addr a.node from H58.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R58_9
  intro s59 H59 K59 _
  have R59_9 := (K59 9).trans R58_9
  exact block59 ha he ok H59 R59_9

private theorem block34 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s34 : State} (H34 : Ready e m a 12 34 s34)
    (R34_9 : get s34 9 = (addr (pos a 5)))
    : Runs e m a s34 ((bodyLog e a).drop 30) := by
  refine store ok ha he H34 31 2 232 H34.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s34 2 = addr a.node from H34.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s35 H35 K35 _
  have R35_9 := (K35 9).trans R34_9
  refine readRoom ha he ok H35 (by decide) (by decide) 10 .messages (by decide) (by decide) rfl _ ?_
  intro s36 H36 R36_10 K36
  have R36_9 := (K36 9 (by decide) (by decide)).trans R35_9
  refine register ha H36 (by decide) 11 (by decide) (by decide) (addr 96)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 96) s36 = _
    exact movZStep ..
  intro s37 H37 _ R37_11 _ K37
  have R37_9 := (K37 9 (by decide) (by decide)).trans R36_9
  have R37_10 := (K37 10 (by decide) (by decide)).trans R36_10
  refine register ha H37 (by decide) 9 (by decide) (by decide) (addr (pos a 6))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s37 = _
    rw [maddStep,R37_9,R37_10,R37_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s38 H38 _ R38_9 _ K38
  refine store ok ha he H38 9 2 256 H38.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s38 2 = addr a.node from H38.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R38_9
  intro s39 H39 K39 _
  have R39_9 := (K39 9).trans R38_9
  refine store ok ha he H39 31 2 264 H39.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s39 2 = addr a.node from H39.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s40 H40 K40 _
  have R40_9 := (K40 9).trans R39_9
  refine readRoom ha he ok H40 (by decide) (by decide) 10 .blobs (by decide) (by decide) rfl _ ?_
  intro s41 H41 R41_10 K41
  have R41_9 := (K41 9 (by decide) (by decide)).trans R40_9
  refine register ha H41 (by decide) 11 (by decide) (by decide) (addr 72)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 72) s41 = _
    exact movZStep ..
  intro s42 H42 _ R42_11 _ K42
  have R42_9 := (K42 9 (by decide) (by decide)).trans R41_9
  have R42_10 := (K42 10 (by decide) (by decide)).trans R41_10
  refine register ha H42 (by decide) 9 (by decide) (by decide) (addr (pos a 7))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H42.pc,H42.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s42 = _
    rw [maddStep,R42_9,R42_10,R42_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s43 H43 _ R43_9 _ K43
  refine store ok ha he H43 9 2 3592 H43.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s43 2 = addr a.node from H43.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R43_9
  intro s44 H44 K44 _
  have R44_9 := (K44 9).trans R43_9
  refine store ok ha he H44 31 2 3600 H44.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s44 2 = addr a.node from H44.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s45 H45 K45 _
  have R45_9 := (K45 9).trans R44_9
  refine readRoom ha he ok H45 (by decide) (by decide) 10 .apiStreams (by decide) (by decide) rfl _ ?_
  intro s46 H46 R46_10 K46
  have R46_9 := (K46 9 (by decide) (by decide)).trans R45_9
  refine register ha H46 (by decide) 11 (by decide) (by decide) (addr 720)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H46.pc,H46.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 720) s46 = _
    exact movZStep ..
  intro s47 H47 _ R47_11 _ K47
  have R47_9 := (K47 9 (by decide) (by decide)).trans R46_9
  have R47_10 := (K47 10 (by decide) (by decide)).trans R46_10
  refine register ha H47 (by decide) 9 (by decide) (by decide) (addr (pos a 8))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H47.pc,H47.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s47 = _
    rw [maddStep,R47_9,R47_10,R47_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s48 H48 _ R48_9 _ K48
  refine store ok ha he H48 9 2 3664 H48.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s48 2 = addr a.node from H48.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R48_9
  intro s49 H49 K49 _
  have R49_9 := (K49 9).trans R48_9
  exact block49 ha he ok H49 R49_9

private theorem block19 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s19 : State} (H19 : Ready e m a 5 19 s19)
    (R19_9 : get s19 9 = (addr (pos a 2)))
    (R19_12 : get s19 12 = (addr (NodeSize.streamStride a.r)))
    : Runs e m a s19 ((bodyLog e a).drop 15) := by
  refine store ok ha he H19 9 2 96 H19.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s19 2 = addr a.node from H19.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R19_9
  intro s20 H20 K20 _
  have R20_9 := (K20 9).trans R19_9
  have R20_12 := (K20 12).trans R19_12
  refine store ok ha he H20 31 2 104 H20.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s20 2 = addr a.node from H20.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s21 H21 K21 _
  have R21_9 := (K21 9).trans R20_9
  have R21_12 := (K21 12).trans R20_12
  refine readRoom ha he ok H21 (by decide) (by decide) 10 .powBlocks (by decide) (by decide) rfl _ ?_
  intro s22 H22 R22_10 K22
  have R22_9 := (K22 9 (by decide) (by decide)).trans R21_9
  have R22_12 := (K22 12 (by decide) (by decide)).trans R21_12
  refine register ha H22 (by decide) 11 (by decide) (by decide) (addr 96)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 96) s22 = _
    exact movZStep ..
  intro s23 H23 _ R23_11 _ K23
  have R23_9 := (K23 9 (by decide) (by decide)).trans R22_9
  have R23_10 := (K23 10 (by decide) (by decide)).trans R22_10
  have R23_12 := (K23 12 (by decide) (by decide)).trans R22_12
  refine register ha H23 (by decide) 9 (by decide) (by decide) (addr (pos a 3))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s23 = _
    rw [maddStep,R23_9,R23_10,R23_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s24 H24 _ R24_9 _ K24
  have R24_12 := (K24 12 (by decide) (by decide)).trans R23_12
  refine store ok ha he H24 9 2 120 H24.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s24 2 = addr a.node from H24.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R24_9
  intro s25 H25 K25 _
  have R25_9 := (K25 9).trans R24_9
  have R25_12 := (K25 12).trans R24_12
  refine store ok ha he H25 31 2 128 H25.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s25 2 = addr a.node from H25.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s26 H26 K26 _
  have R26_9 := (K26 9).trans R25_9
  have R26_12 := (K26 12).trans R25_12
  refine readRoom ha he ok H26 (by decide) (by decide) 10 .peers (by decide) (by decide) rfl _ ?_
  intro s27 H27 R27_10 K27
  have R27_9 := (K27 9 (by decide) (by decide)).trans R26_9
  have R27_12 := (K27 12 (by decide) (by decide)).trans R26_12
  refine register ha H27 (by decide) 11 (by decide) (by decide) (addr 240)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 240) s27 = _
    exact movZStep ..
  intro s28 H28 _ R28_11 _ K28
  have R28_9 := (K28 9 (by decide) (by decide)).trans R27_9
  have R28_10 := (K28 10 (by decide) (by decide)).trans R27_10
  have R28_12 := (K28 12 (by decide) (by decide)).trans R27_12
  refine register ha H28 (by decide) 9 (by decide) (by decide) (addr (pos a 4))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s28 = _
    rw [maddStep,R28_9,R28_10,R28_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s29 H29 _ R29_9 _ K29
  have R29_12 := (K29 12 (by decide) (by decide)).trans R28_12
  refine store ok ha he H29 9 2 136 H29.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s29 2 = addr a.node from H29.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R29_9
  intro s30 H30 K30 _
  have R30_9 := (K30 9).trans R29_9
  have R30_12 := (K30 12).trans R29_12
  refine store ok ha he H30 31 2 144 H30.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s30 2 = addr a.node from H30.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s31 H31 K31 _
  have R31_9 := (K31 9).trans R30_9
  have R31_12 := (K31 12).trans R30_12
  refine readRoom ha he ok H31 (by decide) (by decide) 10 .streams (by decide) (by decide) rfl _ ?_
  intro s32 H32 R32_10 K32
  have R32_9 := (K32 9 (by decide) (by decide)).trans R31_9
  have R32_12 := (K32 12 (by decide) (by decide)).trans R31_12
  refine register ha H32 (by decide) 9 (by decide) (by decide) (addr (pos a 5))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 12) (r 9)) s32 = _
    rw [maddStep,R32_9,R32_10,R32_12,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s33 H33 _ R33_9 _ K33
  refine store ok ha he H33 9 2 224 H33.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s33 2 = addr a.node from H33.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R33_9
  intro s34 H34 K34 _
  have R34_9 := (K34 9).trans R33_9
  exact block34 ha he ok H34 R34_9

private theorem block4 (ha : admitted e m a) (he : Entry m a) (ok : need a ≤ a.extent)
    {s4 : State} (H4 : Ready e m a 0 4 s4)
    : Runs e m a s4 ((bodyLog e a).drop 0) := by
  refine readRoom ha he ok H4 (by decide) (by decide) 12 .requestBytes (by decide) (by decide) rfl _ ?_
  intro s5 H5 R5_12 K5
  refine register ha H5 (by decide) 12 (by decide) (by decide) ((addr (a.r .requestBytes).toNat) + addr 95)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 12 12 95) s5 = _
    rw [incStep,R5_12] <;> rfl
  intro s6 H6 _ R6_12 _ K6
  refine register ha H6 (by decide) 12 (by decide) (by decide) (addr (NodeSize.streamStride a.r))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.logicalImm .W64 .AND (r 12) (r 12) (-8)) s6 = _
    change (put s6 12 (get s6 12 &&& (-8#64))).advancePC = _
    rw [R6_12]
    exact congrArg (fun v => (put s6 12 v).advancePC) (streamWord a)
  intro s7 H7 _ R7_12 _ K7
  refine store ok ha he H7 12 2 168 H7.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s7 2 = addr a.node from H7.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R7_12
  intro s8 H8 K8 _
  have R8_12 := (K8 12).trans R7_12
  refine register ha H8 (by decide) 9 (by decide) (by decide) (addr (pos a 0))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 9 6272) s8 = _
    exact movZStep ..
  intro s9 H9 _ R9_9 _ K9
  have R9_12 := (K9 12 (by decide) (by decide)).trans R8_12
  refine store ok ha he H9 9 2 64 H9.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s9 2 = addr a.node from H9.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R9_9
  intro s10 H10 K10 _
  have R10_9 := (K10 9).trans R9_9
  have R10_12 := (K10 12).trans R9_12
  refine store ok ha he H10 31 2 72 H10.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s10 2 = addr a.node from H10.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s11 H11 K11 _
  have R11_9 := (K11 9).trans R10_9
  have R11_12 := (K11 12).trans R10_12
  refine readRoom ha he ok H11 (by decide) (by decide) 10 .blocks (by decide) (by decide) rfl _ ?_
  intro s12 H12 R12_10 K12
  have R12_9 := (K12 9 (by decide) (by decide)).trans R11_9
  have R12_12 := (K12 12 (by decide) (by decide)).trans R11_12
  refine register ha H12 (by decide) 11 (by decide) (by decide) (addr 248)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 248) s12 = _
    exact movZStep ..
  intro s13 H13 _ R13_11 _ K13
  have R13_9 := (K13 9 (by decide) (by decide)).trans R12_9
  have R13_10 := (K13 10 (by decide) (by decide)).trans R12_10
  have R13_12 := (K13 12 (by decide) (by decide)).trans R12_12
  refine register ha H13 (by decide) 9 (by decide) (by decide) (addr (pos a 1))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s13 = _
    rw [maddStep,R13_9,R13_10,R13_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s14 H14 _ R14_9 _ K14
  have R14_12 := (K14 12 (by decide) (by decide)).trans R13_12
  refine store ok ha he H14 9 2 80 H14.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s14 2 = addr a.node from H14.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · exact R14_9
  intro s15 H15 K15 _
  have R15_9 := (K15 9).trans R14_9
  have R15_12 := (K15 12).trans R14_12
  refine store ok ha he H15 31 2 88 H15.filled (by unfold words;omega) (by decide) rfl ?_ ?_ _ ?_
  · rw [show get s15 2 = addr a.node from H15.arg ha 2 (by decide),← BitVec.ofNat_add]
    rfl
  · rfl
  intro s16 H16 K16 _
  have R16_9 := (K16 9).trans R15_9
  have R16_12 := (K16 12).trans R15_12
  refine readRoom ha he ok H16 (by decide) (by decide) 10 .checkpoints (by decide) (by decide) rfl _ ?_
  intro s17 H17 R17_10 K17
  have R17_9 := (K17 9 (by decide) (by decide)).trans R16_9
  have R17_12 := (K17 12 (by decide) (by decide)).trans R16_12
  refine register ha H17 (by decide) 11 (by decide) (by decide) (addr 48)
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 11 48) s17 = _
    exact movZStep ..
  intro s18 H18 _ R18_11 _ K18
  have R18_9 := (K18 9 (by decide) (by decide)).trans R17_9
  have R18_10 := (K18 10 (by decide) (by decide)).trans R17_10
  have R18_12 := (K18 12 (by decide) (by decide)).trans R17_12
  refine register ha H18 (by decide) 9 (by decide) (by decide) (addr (pos a 2))
    rfl rfl ?_ [] (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.dataProc3 .W64 .MADD (r 9) (r 10) (r 11) (r 9)) s18 = _
    rw [maddStep,R18_9,R18_10,R18_11,← BitVec.ofNat_mul,← BitVec.ofNat_add]
    rfl
  intro s19 H19 _ R19_9 _ K19
  have R19_12 := (K19 12 (by decide) (by decide)).trans R18_12
  exact block19 ha he ok H19 R19_9 R19_12

private theorem untouched (h : Ready e m a 0 i s) : ∀ q, s.mem.read8 q = m q :=
  fun q => h.filled.frame q (by rintro ⟨j,hj,_⟩;omega)

set_option maxHeartbeats 900000 in
theorem execution (ha : machine.admissible e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  simp only [footprint,route,front,List.cons_append,List.nil_append,List.map_cons,eventOf]
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2,initial a h.memory⟩
  refine readInput ha H0 (by decide) 9 1 0 a.required (need a) (by decide) (by decide) rfl ?_
    he.requiredFit (fun _ hw => Or.inr (Or.inl hw)) ?_ _ ?_
  · rw [show get s0 1 = addr a.required from H0.arg ha 1 (by decide)] <;> exact BitVec.add_zero _
  · rw [funext (untouched H0),he.requiredEq]
  intro s1 H1 R1 _
  have sizeFit : Fits a.node 8 := by
    have := he.header;have := he.nodeFit;unfold Fits at *;omega
  refine readInput ha H1 (by decide) 10 2 0 a.node a.extent (by decide) (by decide) rfl ?_
    sizeFit (fun _ hw => Or.inr (Or.inr hw)) ?_ _ ?_
  · rw [show get s1 2 = addr a.node from H1.arg ha 2 (by decide)] <;> exact BitVec.add_zero _
  · rw [funext (untouched H1),he.sizeEq]
  intro s2 H2 R2 K2
  let s3 := (s2.setPState (AddWithCarry64 (get s2 10) (~~~get s2 9) true).2).advancePC
  have H3 : Ready e m a 0 3 s3 :=
    ⟨advancePcAt (s := s2.setPState (AddWithCarry64 (get s2 10) (~~~get s2 9) true).2) H2.pc,H2.running,H2.sp,H2.fp,H2.saved,H2.loaded,
      H2.args,H2.read,H2.write,H2.filled⟩
  have cmp : Fragment e s2 s3 (quiet e 2) :=
    one (i := ⟨2,by decide⟩) ha.1 H2.loaded H2.running H2.pc rfl rfl (cmpStep _ _ 10 9)
      (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  have flag : ConditionHolds .CC s3.pstate = decide (a.extent < need a) := by
    change (!(AddWithCarry64 (get s2 10) (~~~get s2 9) true).2.c) = _
    have hcap : a.extent < 2^64 := he.sizeEq ▸ SeenSize.u64At_lt m a.node
    rw [subC,R2,K2 9 (by decide) (by decide),R1,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show need a < 2^64 from he.valid.2),Nat.mod_eq_of_lt hcap]
    by_cases hl : a.extent < need a
    · simp [hl,Nat.not_le.mpr hl]
    · simp [hl,Nat.le_of_not_lt hl]
  have rest : Runs e m a s3 (quiet e 3 :: (if a.extent < need a then badRows
      else mainRows ++ rounds 0 (responses a)).map (eventOf e a)) := by
    split
    next small =>
      refine jump ha H3 (by decide) 131 ?_ rfl rfl (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) _ ?_
      · change e.prog.evalInst (.bCond .CC 512) s3 = _
        rw [condBranch _ _ _ _ _ flag,decide_eq_true small]
        change s3.setPC (s3.pc+512) = _
        rw [H3.pc,pcAt,BitVec.add_assoc];rfl
      intro u hu _
      exact done ha 131 1 (by decide) rfl rfl u hu.pc hu.running hu.sp hu.fp hu.saved hu.loaded
        (failure small (untouched hu))
    next ok =>
      refine jump ha H3 (by decide) 4 ?_ rfl rfl (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) _ ?_
      · change e.prog.evalInst (.bCond .CC 512) s3 = _
        rw [condBranch _ _ _ _ _ flag,decide_eq_false ok]
        change s3.setPC (s3.pc+4) = _
        rw [H3.pc,pcAt,BitVec.add_assoc];rfl
      intro u hu _
      exact block4 ha he (Nat.le_of_not_lt ok) hu
  obtain ⟨f,wk,post⟩ := rest
  exact ⟨f,cmp _ _ wk,post⟩

attribute [local irreducible] cell

private theorem access (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e a)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  obtain ⟨ev,hev,hv⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨i,act⟩,hr,rfl⟩ := List.mem_map.mp hev
  have hv' := permitted _ hr
  cases act with
  | silent => exact (List.not_mem_nil hv).elim
  | required =>
    obtain rfl := List.mem_singleton.mp hv
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (Or.inl (addr_within_sub he.requiredFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))
  | size =>
    obtain rfl := List.mem_singleton.mp hv
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    have fit : Fits a.node 8 := by have := he.header;have := he.nodeFit;unfold Fits at *;omega
    exact Or.inr (Or.inr (addr_within_sub fit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))
  | room k =>
    obtain rfl := List.mem_singleton.mp hv
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inl (addr_within_sub he.roomFit (NodeSize.fieldFits k) (List.mem_range.mp hj))
  | write n =>
    obtain rfl := List.mem_singleton.mp hv
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    obtain ⟨ok,hn⟩ := hv'.resolve_left (by simp [limit])
    change Writable a (addr (cell a n) + BitVec.ofNat 64 j)
    have hj' : j < 8 := List.mem_range.mp hj
    exact cellInside ok (i := n) hn (addr_within_sub (cellFit he ok hn)
      (by decide : 0+8 ≤ 8) hj')

private theorem callFree (e : Env) (a : Args) : calls e (footprint e a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c h
  obtain ⟨v,hv,hc⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
  cases u <;> cases hc

private theorem stackZero (e : Env) (a : Args) : stackUse e (footprint e a) = 0 := by
  have allSp : ∀ ev ∈ footprint e a, ev.low = e.state.sp := by
    intro ev hv
    obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
    cases u <;> rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.low = e.state.sp) :
      (l.map fun ev => (e.state.sp - ev.low).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons,List.foldl_cons,h ev (List.mem_cons_self ..),BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

private theorem samePath {e f : Env} (a : Args) (hb : e.base = f.base)
    (hs : e.state.sp = f.state.sp) : footprint e a = footprint f a := by
  apply List.map_congr_left
  rintro ⟨i,k⟩ _
  cases k <;> simp only [eventOf,rd,wr,quiet,pcAt,hb,hs]

attribute [local irreducible] footprint

theorem equal : (spec).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution ha he
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => frame q hq,

    fun hn q _ => by change (get f 0).toNat ≠ 0 at hn;have hh := postOk.2;rw [ite_eq_right hn] at hh;exact congrFun hh q, fun _ => rfl, ?_, ?_, ?_, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e (footprint e a) at hc
    rw [callFree e a] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackZero e a)
  · exact lengthBound e m a

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have ht := samePath a hb hs
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    rw [ht]
    simp only [dataBytes,stack,image,hb,hz,hk,hs]
  refine ⟨hd false,hd true,?_,?_,?_⟩
  · exact (callFree e₁ a).trans (callFree e₂ a).symm
  · rfl
  · exact congrArg List.length ht

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.NodeLayout.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rw [samePath a hp.1 hp.2.2.2.2.2.1]



private def sampleArgs : Args := ⟨0x2000038,0x2080000,0x2100000,6392,
  fun k => if k = .dbRoots then 1 else 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (codeWords).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000090 then 1 else
  if q = 0x2080000 ∨ q = 0x2100000 then 248 else
  if q = 0x2080001 ∨ q = 0x2100001 then 24 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 532 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.room)).write 1 (addr sampleArgs.required)).write 2 (addr sampleArgs.node)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 532
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 532 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 532),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 532 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 532 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 532))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    case roomEq =>
      funext k
      apply UInt64.toNat_inj.1
      rw [NodeSize.decodeField]
      cases k <;> decide +kernel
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 6392 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 532 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000038 152 q ∨ Within 0x2080000 8 q ∨ Within 0x2100000 8 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 6392 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_layout
