import LanternProofs.UpgradeHeader
import LanternModels.ARM64.lantern_upgrade_headerImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_upgrade_header.Deneb

open Lantern.Proofs.ARM64.lantern_seen_size (lsl lsr lslStep lsrStep)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeHeader
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subsRegStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 165

abbrev words := lantern_upgrade_header.words1

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

def instrs : Array Instr :=
  #[readField 9 0 456, immOp .ADD 9 9 615, .logicalImm .W64 .AND (r 9) (r 9) (-8), publish 9 2 0,
    readField 9 0 8, publish 9 2 8, readField 9 0 16, publish 9 2 16,
    readField 9 0 24, publish 9 2 24, readField 9 0 32, publish 9 2 32,
    readField 9 0 40, publish 9 2 40, readField 9 0 48, publish 9 2 48,
    readField 9 0 56, publish 9 2 56, readField 9 0 64, publish 9 2 64,
    readField 9 0 72, publish 9 2 72, readField 9 0 80, publish 9 2 80,
    readField 9 0 88, publish 9 2 88, readField 9 0 96, publish 9 2 96,
    readField 9 0 104, publish 9 2 104, readField 9 0 112, publish 9 2 112,
    readField 9 0 120, publish 9 2 120, readField 9 0 128, publish 9 2 128,
    readField 9 0 136, publish 9 2 136, readField 9 0 144, publish 9 2 144,
    readField 9 0 152, publish 9 2 152, readField 9 0 160, publish 9 2 160,
    readField 9 0 168, publish 9 2 168, readField 9 0 176, publish 9 2 176,
    readField 9 0 184, publish 9 2 184, readField 9 0 192, publish 9 2 192,
    readField 9 0 200, publish 9 2 200, readField 9 0 208, publish 9 2 208,
    readField 9 0 216, publish 9 2 216, readField 9 0 224, publish 9 2 224,
    readField 9 0 232, publish 9 2 232, readField 9 0 240, publish 9 2 240,
    readField 9 0 248, publish 9 2 248, readField 9 0 256, publish 9 2 256,
    readField 9 0 264, publish 9 2 264, readField 9 0 272, publish 9 2 272,
    readField 9 0 280, publish 9 2 280, readField 9 0 288, publish 9 2 288,
    readField 9 0 296, publish 9 2 296, readField 9 0 304, publish 9 2 304,
    readField 9 0 312, publish 9 2 312, readField 9 0 320, publish 9 2 320,
    readField 9 0 328, publish 9 2 328, readField 9 0 336, publish 9 2 336,
    readField 9 0 344, publish 9 2 344, readField 9 0 352, publish 9 2 352,
    readField 9 0 360, publish 9 2 360, readField 9 0 368, publish 9 2 368,
    readField 9 0 376, publish 9 2 376, readField 9 0 384, publish 9 2 384,
    readField 9 0 392, publish 9 2 392, readField 9 0 400, publish 9 2 400,
    readField 9 0 408, lsl 9 9 32, lsr 9 9 32, publish 9 2 408,
    readField 9 0 416, publish 9 2 416, readField 9 0 424, publish 9 2 424,
    readField 9 0 432, publish 9 2 432, readField 9 0 440, publish 9 2 440,
    movZ 9 608, publish 9 2 448, readField 9 0 456, publish 9 2 456,
    readField 9 0 464, publish 9 2 464, readField 9 0 472, publish 9 2 472,
    readField 9 0 480, publish 9 2 480, readField 9 0 488, publish 9 2 488,
    readField 9 0 496, publish 9 2 496, readField 9 0 504, publish 9 2 504,
    readField 9 0 512, publish 9 2 512, readField 9 0 520, publish 9 2 520,
    readField 9 0 528, publish 9 2 528, readField 9 0 536, publish 9 2 536,
    readField 9 0 544, publish 9 2 544, readField 9 0 552, publish 9 2 552,
    readField 9 0 560, publish 9 2 560, readField 9 0 568, publish 9 2 568,
    readField 9 0 576, publish 9 2 576, readField 9 0 584, publish 9 2 584,
    movZ 9 0, publish 9 2 592, publish 9 2 600, readField 9 1 0,
    publish 9 2 608, readField 9 1 8, publish 9 2 616, readField 9 1 16,
    publish 9 2 624, readField 9 1 24, publish 9 2 632, movZ 0 0,
    retInst]

theorem decoded (i : Fin 165) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 660
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 ((spec).readable m a) ((spec).writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := fun e m a => admitted e m a ∧ a.stage = .deneb
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic




private theorem fetch {e : Env} (h : Image e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 165} (pc : s.pc = pcAt e i.val) :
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
  have hsize : e.prog.code.length = 660 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 660 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 165}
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

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 165)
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
    (src base : Nat) (d : Nat) (filled : Filled m a n s.mem.read8) (hn : n < slots a.stage) (hi : i < 165) (fetchOp : (instrs)[i]! = publish src base (addr d))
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
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (inOutput hn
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
    · exact codeAfterStore ha.1 hf v (fun q hq => ha.2.dataApart q (inOutput hn hq)) h.loaded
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
    · exact (filled.next (m'' := post.read8) he hn
        ⟨bound he _,(readLE_write64 s.mem _ v hf).trans (Nat.mod_eq_of_lt (bound he n))⟩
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

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 165)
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




private theorem readInput (ha : admitted e m a) (he : Entry m a)
    (h : Ready e m a n i s) (hi : i < 165) (b d : Nat) (hb : b < 2)
    (lim : d+8 ≤ extent a b) (op : instrs[i]! = readField 9 b (addr d))
    (log : List Event) (next : ∀ t, Ready e m a n (i+1) t →
      get t 9 = addr (u64At m (origin a b + d)) → Runs e m a t log) :
    Runs e m a s (rd e i (origin a b+d) 8 :: log) := by
  have ptr : get s b + addr d = addr (origin a b+d) := by
    rw [h.arg ha b (by omega),← BitVec.ofNat_add]
    have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  have r := h.readWord (inputFit he b d lim) (fun _ => inInput _ _ lim)
  refine register ha h hi 9 (by decide) (by decide) (addr (u64At m (origin a b+d))) ?_ ?_ ?_
    [⟨false,addr (origin a b+d),8⟩] ?_ log (fun t ht _ v _ _ => next t ht v)
  all_goals rw [op]
  · rfl
  · rfl
  · rw [loadField _ _ _ _ _ (by rw [ptr];exact r.1),ptr,r.2,readSame he h.filled b d lim]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩

private theorem writeOutput (ha : admitted e m a) (he : Entry m a) (h : Ready e m a n i s)
    (hn : n < slots a.stage) (hi : i < 165) (op : instrs[i]! = publish 9 2 (addr (n*8)))
    (v : get s 9 = addr (field m a n))
    (log : List Event) (next : ∀ t, Ready e m a (n+1) (i+1) t →
      get t 9 = get s 9 → Runs e m a t log) : Runs e m a s (wr e i (cell a n)::log) := by
  refine store ha he h 9 2 (n*8) h.filled hn hi op ?_ v log (fun t ht keep _ => next t ht (keep 9))
  rw [show get s 2 = addr a.header from h.arg ha 2 (by decide),← BitVec.ofNat_add]

def footprint (e : Env) (a : Args) : List Event :=
  [rd e 0 (origin a 0+456) 8, quiet e 1, quiet e 2, wr e 3 (cell a 0),
    rd e 4 (origin a 0+8) 8, wr e 5 (cell a 1), rd e 6 (origin a 0+16) 8, wr e 7 (cell a 2),
    rd e 8 (origin a 0+24) 8, wr e 9 (cell a 3), rd e 10 (origin a 0+32) 8, wr e 11 (cell a 4),
    rd e 12 (origin a 0+40) 8, wr e 13 (cell a 5), rd e 14 (origin a 0+48) 8, wr e 15 (cell a 6),
    rd e 16 (origin a 0+56) 8, wr e 17 (cell a 7), rd e 18 (origin a 0+64) 8, wr e 19 (cell a 8),
    rd e 20 (origin a 0+72) 8, wr e 21 (cell a 9), rd e 22 (origin a 0+80) 8, wr e 23 (cell a 10),
    rd e 24 (origin a 0+88) 8, wr e 25 (cell a 11), rd e 26 (origin a 0+96) 8, wr e 27 (cell a 12),
    rd e 28 (origin a 0+104) 8, wr e 29 (cell a 13), rd e 30 (origin a 0+112) 8, wr e 31 (cell a 14),
    rd e 32 (origin a 0+120) 8, wr e 33 (cell a 15), rd e 34 (origin a 0+128) 8, wr e 35 (cell a 16),
    rd e 36 (origin a 0+136) 8, wr e 37 (cell a 17), rd e 38 (origin a 0+144) 8, wr e 39 (cell a 18),
    rd e 40 (origin a 0+152) 8, wr e 41 (cell a 19), rd e 42 (origin a 0+160) 8, wr e 43 (cell a 20),
    rd e 44 (origin a 0+168) 8, wr e 45 (cell a 21), rd e 46 (origin a 0+176) 8, wr e 47 (cell a 22),
    rd e 48 (origin a 0+184) 8, wr e 49 (cell a 23), rd e 50 (origin a 0+192) 8, wr e 51 (cell a 24),
    rd e 52 (origin a 0+200) 8, wr e 53 (cell a 25), rd e 54 (origin a 0+208) 8, wr e 55 (cell a 26),
    rd e 56 (origin a 0+216) 8, wr e 57 (cell a 27), rd e 58 (origin a 0+224) 8, wr e 59 (cell a 28),
    rd e 60 (origin a 0+232) 8, wr e 61 (cell a 29), rd e 62 (origin a 0+240) 8, wr e 63 (cell a 30),
    rd e 64 (origin a 0+248) 8, wr e 65 (cell a 31), rd e 66 (origin a 0+256) 8, wr e 67 (cell a 32),
    rd e 68 (origin a 0+264) 8, wr e 69 (cell a 33), rd e 70 (origin a 0+272) 8, wr e 71 (cell a 34),
    rd e 72 (origin a 0+280) 8, wr e 73 (cell a 35), rd e 74 (origin a 0+288) 8, wr e 75 (cell a 36),
    rd e 76 (origin a 0+296) 8, wr e 77 (cell a 37), rd e 78 (origin a 0+304) 8, wr e 79 (cell a 38),
    rd e 80 (origin a 0+312) 8, wr e 81 (cell a 39), rd e 82 (origin a 0+320) 8, wr e 83 (cell a 40),
    rd e 84 (origin a 0+328) 8, wr e 85 (cell a 41), rd e 86 (origin a 0+336) 8, wr e 87 (cell a 42),
    rd e 88 (origin a 0+344) 8, wr e 89 (cell a 43), rd e 90 (origin a 0+352) 8, wr e 91 (cell a 44),
    rd e 92 (origin a 0+360) 8, wr e 93 (cell a 45), rd e 94 (origin a 0+368) 8, wr e 95 (cell a 46),
    rd e 96 (origin a 0+376) 8, wr e 97 (cell a 47), rd e 98 (origin a 0+384) 8, wr e 99 (cell a 48),
    rd e 100 (origin a 0+392) 8, wr e 101 (cell a 49), rd e 102 (origin a 0+400) 8, wr e 103 (cell a 50),
    rd e 104 (origin a 0+408) 8, quiet e 105, quiet e 106, wr e 107 (cell a 51),
    rd e 108 (origin a 0+416) 8, wr e 109 (cell a 52), rd e 110 (origin a 0+424) 8, wr e 111 (cell a 53),
    rd e 112 (origin a 0+432) 8, wr e 113 (cell a 54), rd e 114 (origin a 0+440) 8, wr e 115 (cell a 55),
    quiet e 116, wr e 117 (cell a 56), rd e 118 (origin a 0+456) 8, wr e 119 (cell a 57),
    rd e 120 (origin a 0+464) 8, wr e 121 (cell a 58), rd e 122 (origin a 0+472) 8, wr e 123 (cell a 59),
    rd e 124 (origin a 0+480) 8, wr e 125 (cell a 60), rd e 126 (origin a 0+488) 8, wr e 127 (cell a 61),
    rd e 128 (origin a 0+496) 8, wr e 129 (cell a 62), rd e 130 (origin a 0+504) 8, wr e 131 (cell a 63),
    rd e 132 (origin a 0+512) 8, wr e 133 (cell a 64), rd e 134 (origin a 0+520) 8, wr e 135 (cell a 65),
    rd e 136 (origin a 0+528) 8, wr e 137 (cell a 66), rd e 138 (origin a 0+536) 8, wr e 139 (cell a 67),
    rd e 140 (origin a 0+544) 8, wr e 141 (cell a 68), rd e 142 (origin a 0+552) 8, wr e 143 (cell a 69),
    rd e 144 (origin a 0+560) 8, wr e 145 (cell a 70), rd e 146 (origin a 0+568) 8, wr e 147 (cell a 71),
    rd e 148 (origin a 0+576) 8, wr e 149 (cell a 72), rd e 150 (origin a 0+584) 8, wr e 151 (cell a 73),
    quiet e 152, wr e 153 (cell a 74), wr e 154 (cell a 75), rd e 155 (origin a 1+0) 8,
    wr e 156 (cell a 76), rd e 157 (origin a 1+8) 8, wr e 158 (cell a 77), rd e 159 (origin a 1+16) 8,
    wr e 160 (cell a 78), rd e 161 (origin a 1+24) 8, wr e 162 (cell a 79), quiet e 163,
    quiet e 164]

private theorem part144 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s144 : State} (H144 : Ready e m a 70 144 s144) :
    Runs e m a s144 ((footprint e a).drop 144) := by
  refine readInput ha he H144 (by decide) 0 560 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s145 H145 V145
  refine writeOutput ha he H145 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V145]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s146 H146 keep146
  refine readInput ha he H146 (by decide) 0 568 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s147 H147 V147
  refine writeOutput ha he H147 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V147]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s148 H148 keep148
  refine readInput ha he H148 (by decide) 0 576 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s149 H149 V149
  refine writeOutput ha he H149 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V149]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s150 H150 keep150
  refine readInput ha he H150 (by decide) 0 584 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s151 H151 V151
  refine writeOutput ha he H151 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V151]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s152 H152 keep152
  refine register ha H152 (by decide) 9 (by decide) (by decide) (addr 0) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H152.pc,H152.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 9 0) s152 = _
    rfl
  intro s153 H153 _ V153 _ _
  refine writeOutput ha he H153 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V153]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s154 H154 keep154
  refine writeOutput ha he H154 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [keep154,V153]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s155 H155 keep155
  refine readInput ha he H155 (by decide) 1 0 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s156 H156 V156
  refine writeOutput ha he H156 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V156]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s157 H157 keep157
  refine readInput ha he H157 (by decide) 1 8 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s158 H158 V158
  refine writeOutput ha he H158 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V158]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s159 H159 keep159
  refine readInput ha he H159 (by decide) 1 16 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s160 H160 V160
  refine writeOutput ha he H160 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V160]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s161 H161 keep161
  refine readInput ha he H161 (by decide) 1 24 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s162 H162 V162
  refine writeOutput ha he H162 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V162]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s163 H163 keep163
  exact done ha 163 0 (by decide) rfl rfl s163 H163.pc H163.running H163.sp H163.fp H163.saved
    H163.loaded (Copied.finish (by rw [hs];exact H163.filled))

private theorem part126 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s126 : State} (H126 : Ready e m a 61 126 s126) :
    Runs e m a s126 ((footprint e a).drop 126) := by
  refine readInput ha he H126 (by decide) 0 488 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s127 H127 V127
  refine writeOutput ha he H127 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V127]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s128 H128 keep128
  refine readInput ha he H128 (by decide) 0 496 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s129 H129 V129
  refine writeOutput ha he H129 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V129]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s130 H130 keep130
  refine readInput ha he H130 (by decide) 0 504 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s131 H131 V131
  refine writeOutput ha he H131 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V131]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s132 H132 keep132
  refine readInput ha he H132 (by decide) 0 512 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s133 H133 V133
  refine writeOutput ha he H133 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V133]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s134 H134 keep134
  refine readInput ha he H134 (by decide) 0 520 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s135 H135 V135
  refine writeOutput ha he H135 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V135]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s136 H136 keep136
  refine readInput ha he H136 (by decide) 0 528 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s137 H137 V137
  refine writeOutput ha he H137 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V137]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s138 H138 keep138
  refine readInput ha he H138 (by decide) 0 536 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s139 H139 V139
  refine writeOutput ha he H139 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V139]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s140 H140 keep140
  refine readInput ha he H140 (by decide) 0 544 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s141 H141 V141
  refine writeOutput ha he H141 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V141]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s142 H142 keep142
  refine readInput ha he H142 (by decide) 0 552 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s143 H143 V143
  refine writeOutput ha he H143 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V143]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s144 H144 keep144
  exact part144 ha he hs H144

private theorem part108 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s108 : State} (H108 : Ready e m a 52 108 s108) :
    Runs e m a s108 ((footprint e a).drop 108) := by
  refine readInput ha he H108 (by decide) 0 416 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s109 H109 V109
  refine writeOutput ha he H109 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V109]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s110 H110 keep110
  refine readInput ha he H110 (by decide) 0 424 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s111 H111 V111
  refine writeOutput ha he H111 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V111]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s112 H112 keep112
  refine readInput ha he H112 (by decide) 0 432 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s113 H113 V113
  refine writeOutput ha he H113 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V113]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s114 H114 keep114
  refine readInput ha he H114 (by decide) 0 440 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s115 H115 V115
  refine writeOutput ha he H115 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V115]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s116 H116 keep116
  refine register ha H116 (by decide) 9 (by decide) (by decide) (addr 608) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H116.pc,H116.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (movZ 9 608) s116 = _
    rfl
  intro s117 H117 _ V117 _ _
  refine writeOutput ha he H117 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V117]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s118 H118 keep118
  refine readInput ha he H118 (by decide) 0 456 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s119 H119 V119
  refine writeOutput ha he H119 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V119]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s120 H120 keep120
  refine readInput ha he H120 (by decide) 0 464 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s121 H121 V121
  refine writeOutput ha he H121 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V121]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s122 H122 keep122
  refine readInput ha he H122 (by decide) 0 472 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s123 H123 V123
  refine writeOutput ha he H123 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V123]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s124 H124 keep124
  refine readInput ha he H124 (by decide) 0 480 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s125 H125 V125
  refine writeOutput ha he H125 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V125]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s126 H126 keep126
  exact part126 ha he hs H126

private theorem part90 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s90 : State} (H90 : Ready e m a 44 90 s90) :
    Runs e m a s90 ((footprint e a).drop 90) := by
  refine readInput ha he H90 (by decide) 0 352 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s91 H91 V91
  refine writeOutput ha he H91 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V91]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s92 H92 keep92
  refine readInput ha he H92 (by decide) 0 360 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s93 H93 V93
  refine writeOutput ha he H93 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V93]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s94 H94 keep94
  refine readInput ha he H94 (by decide) 0 368 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s95 H95 V95
  refine writeOutput ha he H95 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V95]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s96 H96 keep96
  refine readInput ha he H96 (by decide) 0 376 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s97 H97 V97
  refine writeOutput ha he H97 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V97]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s98 H98 keep98
  refine readInput ha he H98 (by decide) 0 384 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s99 H99 V99
  refine writeOutput ha he H99 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V99]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s100 H100 keep100
  refine readInput ha he H100 (by decide) 0 392 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s101 H101 V101
  refine writeOutput ha he H101 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V101]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s102 H102 keep102
  refine readInput ha he H102 (by decide) 0 400 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s103 H103 V103
  refine writeOutput ha he H103 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V103]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s104 H104 keep104
  refine readInput ha he H104 (by decide) 0 408 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s105 H105 V105
  refine register ha H105 (by decide) 9 (by decide) (by decide) (addr (u64At m (a.pre+408)) <<< (32 : Nat)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H105.pc,H105.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsl 9 9 32) s105 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s105 9 (get s105 9 <<< (32 : Nat))).advancePC = _
    rw [V105] <;> rfl
  intro s106 H106 _ V106 _ _
  refine register ha H106 (by decide) 9 (by decide) (by decide) (addr (clean (u64At m (a.pre+408)))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H106.pc,H106.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (lsr 9 9 32) s106 = _
    rw [lsrStep _ _ _ _ _ (by decide)]
    change (put s106 9 (get s106 9 >>> (32 : Nat))).advancePC = _
    rw [V106,cleanWord] <;> rfl
  intro s107 H107 _ V107 _ _
  refine writeOutput ha he H107 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V107]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s108 H108 keep108
  exact part108 ha he hs H108

private theorem part72 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s72 : State} (H72 : Ready e m a 35 72 s72) :
    Runs e m a s72 ((footprint e a).drop 72) := by
  refine readInput ha he H72 (by decide) 0 280 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s73 H73 V73
  refine writeOutput ha he H73 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V73]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s74 H74 keep74
  refine readInput ha he H74 (by decide) 0 288 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s75 H75 V75
  refine writeOutput ha he H75 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V75]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s76 H76 keep76
  refine readInput ha he H76 (by decide) 0 296 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s77 H77 V77
  refine writeOutput ha he H77 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V77]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s78 H78 keep78
  refine readInput ha he H78 (by decide) 0 304 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s79 H79 V79
  refine writeOutput ha he H79 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V79]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s80 H80 keep80
  refine readInput ha he H80 (by decide) 0 312 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s81 H81 V81
  refine writeOutput ha he H81 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V81]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s82 H82 keep82
  refine readInput ha he H82 (by decide) 0 320 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s83 H83 V83
  refine writeOutput ha he H83 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V83]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s84 H84 keep84
  refine readInput ha he H84 (by decide) 0 328 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s85 H85 V85
  refine writeOutput ha he H85 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V85]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s86 H86 keep86
  refine readInput ha he H86 (by decide) 0 336 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s87 H87 V87
  refine writeOutput ha he H87 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V87]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s88 H88 keep88
  refine readInput ha he H88 (by decide) 0 344 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s89 H89 V89
  refine writeOutput ha he H89 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V89]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s90 H90 keep90
  exact part90 ha he hs H90

private theorem part54 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s54 : State} (H54 : Ready e m a 26 54 s54) :
    Runs e m a s54 ((footprint e a).drop 54) := by
  refine readInput ha he H54 (by decide) 0 208 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s55 H55 V55
  refine writeOutput ha he H55 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V55]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s56 H56 keep56
  refine readInput ha he H56 (by decide) 0 216 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s57 H57 V57
  refine writeOutput ha he H57 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V57]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s58 H58 keep58
  refine readInput ha he H58 (by decide) 0 224 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s59 H59 V59
  refine writeOutput ha he H59 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V59]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s60 H60 keep60
  refine readInput ha he H60 (by decide) 0 232 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s61 H61 V61
  refine writeOutput ha he H61 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V61]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s62 H62 keep62
  refine readInput ha he H62 (by decide) 0 240 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s63 H63 V63
  refine writeOutput ha he H63 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V63]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s64 H64 keep64
  refine readInput ha he H64 (by decide) 0 248 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s65 H65 V65
  refine writeOutput ha he H65 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V65]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s66 H66 keep66
  refine readInput ha he H66 (by decide) 0 256 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s67 H67 V67
  refine writeOutput ha he H67 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V67]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s68 H68 keep68
  refine readInput ha he H68 (by decide) 0 264 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s69 H69 V69
  refine writeOutput ha he H69 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V69]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s70 H70 keep70
  refine readInput ha he H70 (by decide) 0 272 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s71 H71 V71
  refine writeOutput ha he H71 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V71]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s72 H72 keep72
  exact part72 ha he hs H72

private theorem part36 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s36 : State} (H36 : Ready e m a 17 36 s36) :
    Runs e m a s36 ((footprint e a).drop 36) := by
  refine readInput ha he H36 (by decide) 0 136 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s37 H37 V37
  refine writeOutput ha he H37 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V37]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s38 H38 keep38
  refine readInput ha he H38 (by decide) 0 144 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s39 H39 V39
  refine writeOutput ha he H39 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V39]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s40 H40 keep40
  refine readInput ha he H40 (by decide) 0 152 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s41 H41 V41
  refine writeOutput ha he H41 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V41]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s42 H42 keep42
  refine readInput ha he H42 (by decide) 0 160 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s43 H43 V43
  refine writeOutput ha he H43 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V43]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s44 H44 keep44
  refine readInput ha he H44 (by decide) 0 168 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s45 H45 V45
  refine writeOutput ha he H45 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V45]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s46 H46 keep46
  refine readInput ha he H46 (by decide) 0 176 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s47 H47 V47
  refine writeOutput ha he H47 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V47]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s48 H48 keep48
  refine readInput ha he H48 (by decide) 0 184 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s49 H49 V49
  refine writeOutput ha he H49 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V49]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s50 H50 keep50
  refine readInput ha he H50 (by decide) 0 192 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s51 H51 V51
  refine writeOutput ha he H51 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V51]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s52 H52 keep52
  refine readInput ha he H52 (by decide) 0 200 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s53 H53 V53
  refine writeOutput ha he H53 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V53]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s54 H54 keep54
  exact part54 ha he hs H54

private theorem part18 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s18 : State} (H18 : Ready e m a 8 18 s18) :
    Runs e m a s18 ((footprint e a).drop 18) := by
  refine readInput ha he H18 (by decide) 0 64 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s19 H19 V19
  refine writeOutput ha he H19 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V19]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s20 H20 keep20
  refine readInput ha he H20 (by decide) 0 72 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s21 H21 V21
  refine writeOutput ha he H21 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V21]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s22 H22 keep22
  refine readInput ha he H22 (by decide) 0 80 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s23 H23 V23
  refine writeOutput ha he H23 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V23]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s24 H24 keep24
  refine readInput ha he H24 (by decide) 0 88 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s25 H25 V25
  refine writeOutput ha he H25 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V25]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s26 H26 keep26
  refine readInput ha he H26 (by decide) 0 96 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s27 H27 V27
  refine writeOutput ha he H27 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V27]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s28 H28 keep28
  refine readInput ha he H28 (by decide) 0 104 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s29 H29 V29
  refine writeOutput ha he H29 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V29]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s30 H30 keep30
  refine readInput ha he H30 (by decide) 0 112 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s31 H31 V31
  refine writeOutput ha he H31 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V31]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s32 H32 keep32
  refine readInput ha he H32 (by decide) 0 120 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s33 H33 V33
  refine writeOutput ha he H33 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V33]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s34 H34 keep34
  refine readInput ha he H34 (by decide) 0 128 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s35 H35 V35
  refine writeOutput ha he H35 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V35]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s36 H36 keep36
  exact part36 ha he hs H36

private theorem part0 (ha : admitted e m a) (he : Entry m a) (hs : a.stage = .deneb)
    {s0 : State} (H0 : Ready e m a 0 0 s0) :
    Runs e m a s0 ((footprint e a).drop 0) := by
  refine readInput ha he H0 (by decide) 0 456 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s1 H1 V1
  refine register ha H1 (by decide) 9 (by decide) (by decide) (addr (count m a) + addr 615) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 9 9 615) s1 = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,addWithCarry64_false_res]
    change (put s1 9 (get s1 9 + addr 615)).advancePC = _
    rw [V1] <;> rfl
  intro s2 H2 _ V2 _ _
  refine register ha H2 (by decide) 9 (by decide) (by decide) (addr (608 + roundUp8 (count m a))) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (.logicalImm .W64 .AND (r 9) (r 9) (-8)) s2 = _
    change (put s2 9 (get s2 9 &&& (-8#64))).advancePC = _
    rw [V2]
    exact congrArg (fun z => (put s2 9 z).advancePC) (sizeWord .deneb _ he.bound)
  intro s3 H3 _ V3 _ _
  refine writeOutput ha he H3 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V3]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s4 H4 keep4
  refine readInput ha he H4 (by decide) 0 8 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s5 H5 V5
  refine writeOutput ha he H5 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V5]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s6 H6 keep6
  refine readInput ha he H6 (by decide) 0 16 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s7 H7 V7
  refine writeOutput ha he H7 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V7]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s8 H8 keep8
  refine readInput ha he H8 (by decide) 0 24 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s9 H9 V9
  refine writeOutput ha he H9 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V9]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s10 H10 keep10
  refine readInput ha he H10 (by decide) 0 32 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s11 H11 V11
  refine writeOutput ha he H11 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V11]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s12 H12 keep12
  refine readInput ha he H12 (by decide) 0 40 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s13 H13 V13
  refine writeOutput ha he H13 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V13]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s14 H14 keep14
  refine readInput ha he H14 (by decide) 0 48 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s15 H15 V15
  refine writeOutput ha he H15 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V15]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s16 H16 keep16
  refine readInput ha he H16 (by decide) 0 56 (by decide) (by unfold extent;rw [hs];decide) rfl _ ?_
  intro s17 H17 V17
  refine writeOutput ha he H17 (by rw [hs];decide) (by decide) rfl ?_ _ ?_
  · rw [V17]
    simp [field,hs,oldWords,fixedWords,sourceWord,count,origin,fixed] <;> rfl
  intro s18 H18 keep18
  exact part18 ha he hs H18

theorem execution (hx : machine.admissible e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a) := by
  obtain ⟨ha,hs⟩ := hx
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2,initial a h.memory⟩
  exact part0 ha he hs H0

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)


private def layout : List (Nat × Nat) :=
  [(0,456), (2,0), (0,8), (2,8),
    (0,16), (2,16), (0,24), (2,24),
    (0,32), (2,32), (0,40), (2,40),
    (0,48), (2,48), (0,56), (2,56),
    (0,64), (2,64), (0,72), (2,72),
    (0,80), (2,80), (0,88), (2,88),
    (0,96), (2,96), (0,104), (2,104),
    (0,112), (2,112), (0,120), (2,120),
    (0,128), (2,128), (0,136), (2,136),
    (0,144), (2,144), (0,152), (2,152),
    (0,160), (2,160), (0,168), (2,168),
    (0,176), (2,176), (0,184), (2,184),
    (0,192), (2,192), (0,200), (2,200),
    (0,208), (2,208), (0,216), (2,216),
    (0,224), (2,224), (0,232), (2,232),
    (0,240), (2,240), (0,248), (2,248),
    (0,256), (2,256), (0,264), (2,264),
    (0,272), (2,272), (0,280), (2,280),
    (0,288), (2,288), (0,296), (2,296),
    (0,304), (2,304), (0,312), (2,312),
    (0,320), (2,320), (0,328), (2,328),
    (0,336), (2,336), (0,344), (2,344),
    (0,352), (2,352), (0,360), (2,360),
    (0,368), (2,368), (0,376), (2,376),
    (0,384), (2,384), (0,392), (2,392),
    (0,400), (2,400), (0,408), (2,408),
    (0,416), (2,416), (0,424), (2,424),
    (0,432), (2,432), (0,440), (2,440),
    (2,448), (0,456), (2,456), (0,464),
    (2,464), (0,472), (2,472), (0,480),
    (2,480), (0,488), (2,488), (0,496),
    (2,496), (0,504), (2,504), (0,512),
    (2,512), (0,520), (2,520), (0,528),
    (2,528), (0,536), (2,536), (0,544),
    (2,544), (0,552), (2,552), (0,560),
    (2,560), (0,568), (2,568), (0,576),
    (2,576), (0,584), (2,584), (2,592),
    (2,600), (1,0), (2,608), (1,8),
    (2,616), (1,16), (2,624), (1,24),
    (2,632)]

private def item (a : Args) (v : Nat × Nat) : DataAccess :=
  if v.1 = 2 then ⟨true,addr (a.header+v.2),8⟩
  else ⟨false,addr (origin a v.1+v.2),8⟩

private theorem checked : ∀ v ∈ layout,
    v.2+8 ≤ (if v.1 = 2 then 640 else if v.1 = 0 then 592 else 32) := by
  decide +kernel

private theorem access (e : Env) (he : Entry m a) (hs : a.stage = .deneb)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e a)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  have all : (footprint e a).flatMap Event.accesses = layout.map (item a) := rfl
  rw [all] at hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  rw [← beq_iff_eq.mp hw]
  have h := checked v hv
  by_cases test : v.1 = 2
  · simp only [item,test,ite_true] at h hq ⊢
    apply inside he.outFits _ hq
    rw [hs];exact h
  simp only [item,test,ite_false] at h hq ⊢
  have lim : v.2+8 ≤ extent a v.1 := by unfold extent;rw [hs];exact h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact inInput _ _ lim (addr_within_sub (inputFit he _ _ lim)
    (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))

theorem equal : (spec).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution ha he
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (access e he ha.2 true q hq),
    fun q hq => Or.inl (access e he ha.2 false q hq), fun q hq _ _ => frame q hq,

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
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact Nat.le_refl 165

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

abbrev ControlTrace := Lantern.Reference.UpgradeHeader.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, quiet, rd, wr, pcAt, hp.1, hp.2.2.2.2.2.1]



private def sampleArgs : Args := ⟨.deneb, 0x2000038, 0x2080000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 660 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.pre)).write 1 (addr sampleArgs.extra)).write 2 (addr sampleArgs.header)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 660
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 660 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 660),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 660 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 660 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 660))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨?_,rfl⟩
    refine ⟨⟨rfl, rfl, rfl, rfl⟩,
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 640 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 660 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Within 0x2000038 592 q ∨ Within 0x2080000 32 q at hq
      unfold Within at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 640 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_upgrade_header.Deneb
