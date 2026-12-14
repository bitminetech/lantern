import LanternReference.SeenAddRoot
import LanternModels.ARM64.lantern_seen_add_rootImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.SeenAddRoot

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddRoot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 41


abbrev words := lantern_seen_add_root.words0


private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

open Lantern.Proofs.ARM64.lantern_seen_size (lsl lslStep)
def instrs : Array Instr :=
  #[readField 2 0 96, readField 3 0 104, regOp .ADD (r 2) (r 0) (r 2),
    lsl 4 3 7, regOp .ADD (r 2) (r 2) (r 4),
    readField 5 1 0, publish 5 2 0, readField 5 1 8, publish 5 2 8,
    readField 5 1 16, publish 5 2 16, readField 5 1 24, publish 5 2 24,
    readField 5 1 32, publish 5 2 32, readField 5 1 40, publish 5 2 40,
    readField 5 1 48, publish 5 2 48, readField 5 1 56, publish 5 2 56,
    readField 5 1 64, publish 5 2 64, readField 5 1 72, publish 5 2 72,
    readField 5 1 80, publish 5 2 80, readField 5 1 88, publish 5 2 88,
    readField 5 1 96, publish 5 2 96, readField 5 1 104, publish 5 2 104,
    readField 5 1 112, publish 5 2 112, readField 5 1 120, publish 5 2 120,
    immOp .ADD 3 3 1, publish 3 0 104, movZ 0 0, retInst]

theorem decoded (i : Fin 41) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 164
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 41} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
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
  have hsize : e.prog.code.length = 164 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 164 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 41}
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

def footprint (e : Env) (a : Args) : List Event :=
  let rd := fun i p => Event.mk (pcAt e i) e.state.sp [⟨false, addr p, 8⟩] none
  let quiet := fun i => Event.mk (pcAt e i) e.state.sp [] none
  let wr := fun i p => Event.mk (pcAt e i) e.state.sp [⟨true, addr p, 8⟩] none
  [rd 0 (a.seen+96), rd 1 (a.seen+104), quiet 2,
    quiet 3, quiet 4, rd 5 (a.row+0),
    wr 6 (dst a+0), rd 7 (a.row+8), wr 8 (dst a+8),
    rd 9 (a.row+16), wr 10 (dst a+16), rd 11 (a.row+24),
    wr 12 (dst a+24), rd 13 (a.row+32), wr 14 (dst a+32),
    rd 15 (a.row+40), wr 16 (dst a+40), rd 17 (a.row+48),
    wr 18 (dst a+48), rd 19 (a.row+56), wr 20 (dst a+56),
    rd 21 (a.row+64), wr 22 (dst a+64), rd 23 (a.row+72),
    wr 24 (dst a+72), rd 25 (a.row+80), wr 26 (dst a+80),
    rd 27 (a.row+88), wr 28 (dst a+88), rd 29 (a.row+96),
    wr 30 (dst a+96), rd 31 (a.row+104), wr 32 (dst a+104),
    rd 33 (a.row+112), wr 34 (dst a+112), rd 35 (a.row+120),
    wr 36 (dst a+120), quiet 37, wr 38 (countPtr a),
    quiet 39, quiet 40]


private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e (5+n*2)
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  loaded : e.prog.CodeLoaded s.mem
  seen : get s 0 = addr a.seen
  row : get s 1 = addr a.row
  dest : get s 2 = addr (dst a)
  count : get s 3 = addr a.count
  read : ∀ p, Within a.row 128 p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  copied : Copied m a n s.mem.read8

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    spec.result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p)

private theorem wordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n : Nat) (hn : n < 16)
    (fetchRead : instrs[5+n*2]! = readField 5 1 (addr (n*8)))
    (fetchWrite : instrs[6+n*2]! = publish 5 2 (addr (n*8)))
    {s : State} (h : Ready e m a n s) (log : List Event)
    (next : ∀ u, Ready e m a (n+1) u → Runs e m a u log) :
    Runs e m a s
      (⟨pcAt e (5+n*2), e.state.sp, [⟨false,addr (a.row+n*8),8⟩],none⟩ ::
       ⟨pcAt e (6+n*2), e.state.sp, [⟨true,addr (dst a+n*8),8⟩],none⟩ :: log) := by
  let val := addr (u64At m (a.row+n*8))
  let t := (put s 5 val).advancePC
  let post := s.mem.write64 (addr (dst a+n*8)) val
  let u := (t.setMem post).advancePC
  have limit : n*8+8 ≤ 128 := by omega
  have src : get s 1 + addr (n*8) = addr (a.row+n*8) := by rw [h.row,← BitVec.ofNat_add]
  have hc : s.mem.canRead (get s 1 + addr (n*8)) 8 = true := by
    rw [src]
    exact canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (addr_within_sub he.rowFit limit hj))
  have getval : s.mem.read64 (addr (a.row+n*8)) = val := by
    apply BitVec.eq_of_toNat_eq
    unfold val
    rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),h.copied.read he limit,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m _)]
  have w : Fragment e s t ⟨pcAt e (5+n*2),e.state.sp,[⟨false,addr (a.row+n*8),8⟩],none⟩ := by
    apply one (s := s) (i := ⟨5+n*2,by omega⟩) ha.1 h.loaded h.running h.pc
    all_goals rw [fetchRead]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ hc,src,getval]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) src,rfl⟩
  have dest : get t 2 + addr (n*8) = addr (dst a+n*8) := by
    unfold t
    rw [getNext,getPutOther _ _ _ _ (by decide),h.dest,← BitVec.ofNat_add]
  have hw : t.mem.canWrite (get t 2 + addr (n*8)) 8 = true := by
    rw [dest]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (Or.inr (addr_within_sub he.outFits limit hj)))
  have pc : t.pc = pcAt e (6+n*2) := by
    rw [show 6+n*2 = 5+n*2+1 by omega]
    exact advancePcAt (s := put s 5 val) h.pc
  have w' : Fragment e t u ⟨pcAt e (6+n*2),e.state.sp,[⟨true,addr (dst a+n*8),8⟩],none⟩ := by
    apply one (s := t) (i := ⟨6+n*2,by omega⟩) ha.1 h.loaded h.running pc
    all_goals rw [fetchWrite]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ hw,dest,show get t 5 = val by unfold t;rw [getNext,getPutSame _ _ _ (by decide)]]
      rfl
    · exact Event.mk.injEq .. |>.mpr ⟨pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) dest,rfl⟩
  have hf := he.wordFits limit
  have last : Ready e m a (n+1) u := by
    refine ⟨?_,h.running,h.sp,h.fp,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [show 5+(n+1)*2 = 6+n*2+1 by omega]
      exact advancePcAt (s := t.setMem post) pc
    · intro k lo hi
      have ne : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 5 := by
        intro e; have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      change get t k = _
      unfold t;rw [getNext,getPutOther _ _ _ _ ne,h.saved k lo hi]
    · exact codeAfterStore ha.1 hf val (fun p hp => ha.2.dataApart p (offsetWrite limit hp)) h.loaded
    · change get t 0 = _
      unfold t;rw [getNext,getPutOther _ _ _ _ (by decide),h.seen]
    · change get t 1 = _
      unfold t;rw [getNext,getPutOther _ _ _ _ (by decide),h.row]
    · change get t 2 = _
      unfold t;rw [getNext,getPutOther _ _ _ _ (by decide),h.dest]
    · change get t 3 = _
      unfold t;rw [getNext,getPutOther _ _ _ _ (by decide),h.count]
    · intro p hp
      have hr := h.read p hp
      change post.canRead p 1 = true
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.not_eq_true, Bool.and_true, Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hp' : s.mem.isLazyFree p = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr (dst a+n*8)) p val hp']
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp
    · apply h.copied.next he hn
      · exact ⟨SeenSize.u64At_lt _ _, (readLE_write64 s.mem _ val hf).trans
          (Nat.mod_eq_of_lt (SeenSize.u64At_lt m _))⟩
      · exact read8_write64_outside s.mem _ hf val
  obtain ⟨f,walk,postcondition⟩ := next _ last
  exact ⟨f,w _ _ (w' _ _ walk),postcondition⟩

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem incStep (p : Program) (s : State) (j : Nat) :
    p.evalInst (immOp .ADD j j 1) s = (put s j (get s j + 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
    State.readReg,addWithCarry64_false_res]


private def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.state.sp,[],none⟩

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s : State} (h : Ready e m a 16 s) :
    Runs e m a s [quiet e 37,⟨pcAt e 38,e.state.sp,[⟨true,addr (countPtr a),8⟩],none⟩,
      quiet e 39,quiet e 40] := by
  let val := addr (a.count+1)
  let b := (put s 3 val).advancePC
  let c := (b.setMem (s.mem.write64 (addr (countPtr a)) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.countFits val (fun q hq => ha.2.dataApart q (Or.inl hq)) h.loaded
  have pb : b.pc = pcAt e 38 := advancePcAt (s := put s 3 val) (i := 37) h.pc
  have pc : c.pc = pcAt e 39 :=
    advancePcAt (s := b.setMem (s.mem.write64 (addr (countPtr a)) val)) pb
  have pd : d.pc = pcAt e 40 := advancePcAt (s := put c 0 0) pc
  have out : get b 0 + 104 = addr (countPtr a) := by
    unfold b;rw [getNext,getPutOther _ _ _ _ (by decide), h.seen]
    exact (BitVec.ofNat_add ..).symm
  have store : e.prog.evalInst (publish 3 0 104) b = c := by
    have perm : b.mem.canWrite (get b 0 + 104) 8 = true := by
      rw [out]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (Or.inl
        (addr_within_sub he.countFits (by decide : 0 + 8 ≤ 8) hj)))
    rw [storeStep _ _ _ _ _ perm,out,show get b 3 = val by unfold b;rw [getNext,getPutSame _ _ _ (by decide)]]
    rfl
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    unfold b;rw [getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 3 < 18)),h.saved k lo up]
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨40,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 40 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have first : Fragment e s b (quiet e 37) := by
    apply one (s := s) (i := ⟨37,by decide⟩) ha.1 h.loaded h.running h.pc rfl rfl
    · change e.prog.evalInst (immOp .ADD 3 3 1) s = _
      rw [incStep,h.count]
      unfold b val addr;rw [BitVec.ofNat_add]
      rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have second : Fragment e b c ⟨pcAt e 38,e.state.sp,[⟨true,addr (countPtr a),8⟩],none⟩ := by
    apply one (s := b) (i := ⟨38,by decide⟩) ha.1 h.loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) out,rfl⟩
  have third : Fragment e c d (quiet e 39) :=
    one (s := c) (i := ⟨39,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,first _ _ (second _ _ (third _ _ done)),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)

  · have hzero : get f 0 = 0 := by
      simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rw [hzero]
    apply h.copied.finish he
    · exact ⟨he.bound,(readLE_write64 s.mem _ val he.countFits).trans (Nat.mod_eq_of_lt he.bound)⟩
    · exact read8_write64_outside s.mem _ he.countFits val


private theorem headerFits {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) :
    Fits (a.seen+96) 16 := by
  have := he.nodeFits
  unfold Fits at *
  omega

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e a) ∧ (machine).returned e f ∧
      spec.result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have fromArg : get s0 0 = addr a.seen := h.argRegs 0 (by simp [argsList])
  have outArg : get s0 1 = addr a.row := h.argRegs 1 (by simp [argsList])

  let s1 := (put s0 2 (addr a.roots)).advancePC
  let s2 := (put s1 3 (addr a.count)).advancePC
  let s3 := (put s2 2 (addr a.seen + addr a.roots)).advancePC
  let s4 := (put s3 4 (addr a.count <<< 7)).advancePC
  let s5 := (put s4 2 (addr (dst a))).advancePC
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have in0 : get s0 0 + 96 = addr (a.seen + 96) := by
    simp (config := {decide := true}) only [getNext,getPutOther,getPutSame,fromArg,outArg]
    exact (BitVec.ofNat_add ..).symm
  have got0 : e.prog.evalInst (instrs)[0]! s0 = s1 := by
    have perm : s0.mem.canRead (get s0 0 + 96) 8 = true := by
      rw [in0]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl (addr_within_sub (headerFits he) (by decide : 0 + 8 ≤ 16) hj)))
    rw [show instrs[0]! = readField 2 0 96 from rfl, loadField _ _ _ _ _ perm, in0,
      show s0.mem = e.state.mem from rfl, uintRead e ha,he.rootsEq]
    <;> rfl
  have in1 : get s1 0 + 104 = addr (a.seen + 104) := by
    simp (config := {decide := true}) only [s1,getNext,getPutOther,getPutSame,fromArg,outArg]
    exact (BitVec.ofNat_add ..).symm
  have got1 : e.prog.evalInst (instrs)[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 0 + 104) 8 = true := by
      rw [in1]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl (addr_within_sub (headerFits he) (by decide : 8 + 8 ≤ 16) hj)))
    rw [show instrs[1]! = readField 3 0 104 from rfl, loadField _ _ _ _ _ perm, in1,
      show s1.mem = e.state.mem from rfl, uintRead e ha,show u64At m (a.seen+104) = a.count from he.countEq]
    <;> rfl

  have got2 : e.prog.evalInst instrs[2]! s2 = s3 := by
    change e.prog.evalInst (regOp .ADD (r 2) (r 0) (r 2)) s2 = _
    rw [addRegStep]
    simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,getPutSame,fromArg]
  have got3 : e.prog.evalInst instrs[3]! s3 = s4 := by
    change e.prog.evalInst (lsl 4 3 7) s3 = _
    rw [lslStep _ _ _ _ _ (by decide) (by decide)]
    change (put s3 4 (get s3 3 <<< 7)).advancePC = _
    simp (config := {decide := true}) only [s4,s3,s2,getNext,getPutOther,getPutSame]
  have got4 : e.prog.evalInst instrs[4]! s4 = s5 := by
    change e.prog.evalInst (regOp .ADD (r 2) (r 2) (r 4)) s4 = _
    rw [addRegStep]
    simp (config := {decide := true}) only [s5,s4,s3,getNext,getPutOther,getPutSame,dst_eq]
  have init : Ready e m a 0 s5 := by
    refine ⟨at5,h.running,rfl,rfl,?_,h.loaded,?_,?_,?_,?_,fun q hq => h.readPerm q (Or.inr hq),
      fun q hq => (h.writePerm q hq).2,initial a h.memory⟩
    · intro k lo up
      simp only [s5,s4,s3,s2,s1,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 2 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 3 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 4 < 18))]
      rfl
    all_goals simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getNext,getPutOther,getPutSame,fromArg,outArg]
  have w0 : Fragment e s0 s1 ⟨pcAt e 0,e.state.sp,[⟨false,addr (a.seen+96),8⟩],none⟩ :=
    one (s := s0) (i := ⟨0,by decide⟩) hi h.loaded h.running at0 rfl rfl got0
      (Event.mk.injEq .. |>.mpr ⟨at0,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in0,rfl⟩)
  have w1 : Fragment e s1 s2 ⟨pcAt e 1,e.state.sp,[⟨false,addr (a.seen+104),8⟩],none⟩ :=
    one (s := s1) (i := ⟨1,by decide⟩) hi h.loaded h.running at1 rfl rfl got1
      (Event.mk.injEq .. |>.mpr ⟨at1,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in1,rfl⟩)
  have w2 : Fragment e s2 s3 (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) hi h.loaded h.running at2 rfl rfl got2
      (Event.mk.injEq .. |>.mpr ⟨at2,rfl,rfl,rfl⟩)
  have w3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) hi h.loaded h.running at3 rfl rfl got3
      (Event.mk.injEq .. |>.mpr ⟨at3,rfl,rfl,rfl⟩)
  have w4 : Fragment e s4 s5 (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) hi h.loaded h.running at4 rfl rfl got4
      (Event.mk.injEq .. |>.mpr ⟨at4,rfl,rfl,rfl⟩)
  have tailWalk : Runs e m a s5 ((footprint e a).drop 5) := by
    refine wordStep he ha 0 (by decide) rfl rfl init _ ?_
    intro u1 H1
    refine wordStep he ha 1 (by decide) rfl rfl H1 _ ?_
    intro u2 H2
    refine wordStep he ha 2 (by decide) rfl rfl H2 _ ?_
    intro u3 H3
    refine wordStep he ha 3 (by decide) rfl rfl H3 _ ?_
    intro u4 H4
    refine wordStep he ha 4 (by decide) rfl rfl H4 _ ?_
    intro u5 H5
    refine wordStep he ha 5 (by decide) rfl rfl H5 _ ?_
    intro u6 H6
    refine wordStep he ha 6 (by decide) rfl rfl H6 _ ?_
    intro u7 H7
    refine wordStep he ha 7 (by decide) rfl rfl H7 _ ?_
    intro u8 H8
    refine wordStep he ha 8 (by decide) rfl rfl H8 _ ?_
    intro u9 H9
    refine wordStep he ha 9 (by decide) rfl rfl H9 _ ?_
    intro u10 H10
    refine wordStep he ha 10 (by decide) rfl rfl H10 _ ?_
    intro u11 H11
    refine wordStep he ha 11 (by decide) rfl rfl H11 _ ?_
    intro u12 H12
    refine wordStep he ha 12 (by decide) rfl rfl H12 _ ?_
    intro u13 H13
    refine wordStep he ha 13 (by decide) rfl rfl H13 _ ?_
    intro u14 H14
    refine wordStep he ha 14 (by decide) rfl rfl H14 _ ?_
    intro u15 H15
    refine wordStep he ha 15 (by decide) rfl rfl H15 _ ?_
    intro u16 H16
    exact finish he ha H16
  obtain ⟨f,walk,post⟩ := tailWalk
  exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ walk)))),post⟩


private theorem access (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e a)) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  change x ∈ [⟨false,addr (a.seen+96+0),8⟩, ⟨false,addr (a.seen+96+8),8⟩,
    ⟨false,addr (a.row+0),8⟩, ⟨true,addr (dst a+0),8⟩,
    ⟨false,addr (a.row+8),8⟩, ⟨true,addr (dst a+8),8⟩,
    ⟨false,addr (a.row+16),8⟩, ⟨true,addr (dst a+16),8⟩,
    ⟨false,addr (a.row+24),8⟩, ⟨true,addr (dst a+24),8⟩,
    ⟨false,addr (a.row+32),8⟩, ⟨true,addr (dst a+32),8⟩,
    ⟨false,addr (a.row+40),8⟩, ⟨true,addr (dst a+40),8⟩,
    ⟨false,addr (a.row+48),8⟩, ⟨true,addr (dst a+48),8⟩,
    ⟨false,addr (a.row+56),8⟩, ⟨true,addr (dst a+56),8⟩,
    ⟨false,addr (a.row+64),8⟩, ⟨true,addr (dst a+64),8⟩,
    ⟨false,addr (a.row+72),8⟩, ⟨true,addr (dst a+72),8⟩,
    ⟨false,addr (a.row+80),8⟩, ⟨true,addr (dst a+80),8⟩,
    ⟨false,addr (a.row+88),8⟩, ⟨true,addr (dst a+88),8⟩,
    ⟨false,addr (a.row+96),8⟩, ⟨true,addr (dst a+96),8⟩,
    ⟨false,addr (a.row+104),8⟩, ⟨true,addr (dst a+104),8⟩,
    ⟨false,addr (a.row+112),8⟩, ⟨true,addr (dst a+112),8⟩,
    ⟨false,addr (a.row+120),8⟩, ⟨true,addr (dst a+120),8⟩,
    ⟨true,addr (countPtr a+0),8⟩] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inl (addr_within_sub (headerFits he) (by decide : 0+8 ≤ 16) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inl (addr_within_sub (headerFits he) (by decide : 8+8 ≤ 16) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 0+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 0+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 8+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 8+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 16+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 16+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 24+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 24+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 32+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 32+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 40+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 40+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 48+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 48+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 56+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 56+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 64+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 64+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 72+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 72+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 80+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 80+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 88+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 88+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 96+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 96+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 104+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 104+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 112+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 112+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.rowFit (by decide : 120+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inr (addr_within_sub he.outFits (by decide : 120+8 ≤ 128) (List.mem_range.mp hj))
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    exact Or.inl (addr_within_sub he.countFits (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => frame q hq,
    fun hn _ _ => (hn postOk.1).elim, fun _ => rfl, ?_, ?_, Nat.le_refl 41, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    simp only [footprint, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    simp only [dataBytes, footprint, pcAt, stack, image, hb, hz, hk, hs]
  exact ⟨hd false, hd true, rfl, rfl, rfl⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.SeenAddRoot.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2100000, 248, 120, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000098 then 120 else if q = 0x2000070 then 248 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 164 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.seen)).write 1 (addr sampleArgs.row)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 164
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 164 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 164),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 164 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164))]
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
      change (0x2000038 + 104 ≤ q.toNat ∧ q.toNat < 0x2000038 + 112) ∨ (0x2000038 + 120 ≤ q.toNat ∧ q.toNat < 0x2000038 + 248) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 164 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 + 96 ≤ q.toNat ∧ q.toNat < 0x2000038 + 112) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 128) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2000038 + 104 ≤ q.toNat ∧ q.toNat < 0x2000038 + 112) ∨ (0x2000038 + 120 ≤ q.toNat ∧ q.toNat < 0x2000038 + 248) at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.SeenAddRoot
