import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AddDeltas
import LanternModels.ARM64.lantern_add_deltasImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AddDeltas

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AddDeltas
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 22*a.count+20

abbrev words := lantern_add_deltas.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

def instrs : Array Instr :=
  #[movZ 14 0, field 11 2 0, immOp .ADD 9 0 24, immOp .ADD 10 1 24,
    .cbz .W64 false (r 11) 44, field 12 9 0, field 13 10 0,
    regOp .ADDS (r 12) (r 12) (r 13), .bCond .CS 48, .cbz .W64 false (r 14) 8,
    publish 12 9 0, immOp .ADD 9 9 8, immOp .ADD 10 10 8, immOp .SUB 11 11 1, .b (-40),
    .cbz .W64 true (r 14) 12, movZ 14 1, .b (-64), movZ 0 0, retInst, movZ 0 4, retInst]

theorem decoded (i : Fin 22) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 88
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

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
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

private theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl



private theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl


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


private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  code : e.prog.CodeLoaded s.mem
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Within a.dst a.extent q → s.mem.canWrite q 1 = true
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  low : ∀ k, k ≤ 2 → get s k = get e.state k
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def wr (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩



def after (e : Env) (a : Args) (write : Bool) (i : Nat) (tail : List Event) :=
  let rest := quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: tail
  quiet e 9 :: (if write then wr e 10 (cell a.dst i) :: rest else rest)

def scan (e : Env) (a : Args) (write : Bool) (tail : List Event) : Nat → Nat → List Event
  | _, 0 => tail
  | i, n+1 => quiet e 4 :: readLog e 5 (cell a.dst i) :: readLog e 6 (cell a.src i) :: quiet e 7 :: quiet e 8 ::
      after e a write i (scan e a write tail (i+1) n)

def startLog (e : Env) (a : Args) (tail : List Event) :=
  readLog e 1 a.query :: quiet e 2 :: quiet e 3 :: tail

def failLog (e : Env) (a : Args) (i : Nat) :=
  quiet e 4 :: readLog e 5 (cell a.dst i) :: readLog e 6 (cell a.src i) :: quiet e 7 :: quiet e 8 ::
    [quiet e 20,quiet e 21]

def successLog (e : Env) :=
  [quiet e 4,quiet e 15,quiet e 18,quiet e 19]

def suffixLog (e : Env) (a : Args) (i : Nat) :=
  if i = a.count then
    quiet e 4 :: quiet e 15 :: quiet e 16 :: quiet e 17 :: startLog e a (scan e a true (successLog e) 0 a.count)
  else failLog e a i

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: startLog e a (scan e a false (suffixLog e a (stop m a)) 0 (stop m a))

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem advance {e : Env} {s : State} {i : Nat} {a : Args}
    (h : Ready e a i s) (d : Nat) (hd : 9 ≤ d ∧ d ≤ 15) (v : BitVec 64) :
    Ready e a (i+1) (put s d v).advancePC := by
  refine ⟨advancePcAt (s := put s d v) h.pc,h.running,h.code,h.read,h.write,h.sp,h.fp,?_,?_⟩
  · intro k hk
    rw [getNext,getPutOther]
    · exact h.low k hk
    intro eq
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro j lo up
    simp only [getNext,getPutOther _ _ _ _ (apartReg lo up (show d < 18 by omega)),h.saved j lo up]

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (hi : i < 22) (op : instrs[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    Fragment e s (put s dst (addr (u64At s.mem.read8 p))).advancePC (readLog e i p) := by
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc]
    exact canRead8_of_canRead1 _ _ (fun j hj => h.read _ (permit j hj))
  apply one (i := ⟨i,hi⟩) ha.1 h.code h.running h.pc
  all_goals simp only [op]
  · rfl
  · rfl
  · rw [loadField _ _ _ _ _ perm,loc]
    have eq : s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
      apply BitVec.eq_of_toNat_eq
      rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]
    rw [eq]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩


private theorem write {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {i : Nat} {s : State} (h : Ready e a i s)
    (p v : Nat) (fit : Fits p 8) (lt : v < 2^64)
    (permit : ∀ q, Within p 8 q → Within a.dst a.extent q)
    (hi : i < 22) (nr : isReturn instrs[i]! = false) (nc : isCall instrs[i]! = false)
    (step : s.mem.canWrite (addr p) 8 = true →
      e.prog.evalInst instrs[i]! s = (s.setMem (s.mem.write64 (addr p) (addr v))).advancePC)
    (eventEq : event instrs[i]! s = wr e i p)
    {log : List Event} (next : ∀ t, Ready e a (i+1) t → (∀ k, get t k = get s k) →
      Lantern.Reference.AddDeltas.Store s.mem.read8 t.mem.read8 p v → Runs e m a t log) :
    Runs e m a s (wr e i p :: log) := by
  have can : s.mem.canWrite (addr p) 8 = true :=
    canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (permit _
      (addr_within_sub fit (by decide : 0+8 ≤ 8) hj)))
  let post := s.mem.write64 (addr p) (addr v)
  let t := (s.setMem post).advancePC
  have w : Fragment e s t (wr e i p) :=
    one (i := ⟨i,hi⟩) ha.1 h.code h.running h.pc nr nc (step can) eventEq
  have T : Ready e a (i+1) t := by
    refine ⟨advancePcAt (s := s.setMem post) h.pc,h.running,
      codeAfterStore ha.1 fit (addr v) (fun q hw => ha.2.dataApart q (permit q hw)) h.code,
      ?_,?_,h.sp,h.fp,h.low,h.saved⟩
    · intro q hw
      change post.canRead q 1 = true
      have hr := h.read q hw
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.not_eq_true,Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hp : s.mem.isLazyFree q = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr p) q (addr v) hp]
    · intro q hw
      change post.canWrite q 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hw
  have store : Lantern.Reference.AddDeltas.Store s.mem.read8 t.mem.read8 p v :=
    ⟨⟨lt,(readLE_write64 s.mem p (addr v) fit).trans (Nat.mod_eq_of_lt lt)⟩,
      read8_write64_outside s.mem _ fit (addr v)⟩
  obtain ⟨f,walk,ok⟩ := next t T (fun _ => rfl) store
  exact ⟨f,w _ _ walk,ok⟩

private theorem done0 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} (h : Ready e a 18 s) (c : result m a 0 s.mem.read8)
    (frame : ∀ q, ¬Within a.dst a.extent q → s.mem.read8 q = m q) :
    Runs e m a s [quiet e 18, quiet e 19] := by
  let d := (put s 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 19 := advancePcAt (s := put s 0 0) h.pc
  have first : Fragment e s d (quiet e 18) :=
    one (i := ⟨18,by decide⟩) ha.1 h.code h.running h.pc rfl rfl
      (movZStep e.prog s 0 0) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨19,by decide⟩) ha.1 h.code pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 19 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  refine ⟨f,first _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,frame⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact c



private theorem done4 {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} (h : Ready e a 20 s) (c : result m a 4 s.mem.read8)
    (frame : ∀ q, ¬Within a.dst a.extent q → s.mem.read8 q = m q) :
    Runs e m a s [quiet e 20, quiet e 21] := by
  let d := (put s 0 4).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 21 := advancePcAt (s := put s 0 4) h.pc
  have first : Fragment e s d (quiet e 20) :=
    one (i := ⟨20,by decide⟩) ha.1 h.code h.running h.pc rfl rfl
      (movZStep e.prog s 0 4) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨21,by decide⟩) ha.1 h.code pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 21 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  refine ⟨f,first _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,frame⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact c



variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {i n : Nat}

private theorem putStep (_ha : admitted e m a) {s : State} (h : Ready e a i s)
    (d : Nat) (hd : 9 ≤ d ∧ d ≤ 15) (v : BitVec 64) (ev : Event)
    (frag : Fragment e s (put s d v).advancePC ev)
    {tail : List Event} (next : ∀ t, Ready e a (i+1) t → t.mem = s.mem → get t d = v →
      (∀ k, k ≤ 15 → k ≠ d → get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (ev :: tail) := by
  obtain ⟨f,w,ok⟩ := next _ (advance h d hd v) rfl
    (by rw [getNext,getPutSame _ _ _ (by intro eq;have := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at this;omega)]) (by
      intro k hk ne
      rw [getNext,getPutOther]
      intro eq
      have := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at this
      omega)
  exact ⟨f,frag _ _ w,ok⟩

private theorem regStep (ha : admitted e m a) {s : State} (h : Ready e a i s)
    (d : Nat) (hd : 9 ≤ d ∧ d ≤ 15) (v : BitVec 64) (hi : i < 22)
    (nr : isReturn instrs[i]! = false) (nc : isCall instrs[i]! = false)
    (eq : e.prog.evalInst instrs[i]! s = (put s d v).advancePC)
    (ev : event instrs[i]! s = quiet e i)
    {tail : List Event} (next : ∀ t, Ready e a (i+1) t → t.mem = s.mem → get t d = v →
      (∀ k, k ≤ 15 → k ≠ d → get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e i :: tail) :=
  putStep ha h d hd v _ (one (i := ⟨i,hi⟩) ha.1 h.code h.running h.pc nr nc eq ev) next

private theorem predStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 11 11 1) s = (put s 11 (get s 11 - 1)).advancePC := by
  change (put s 11 (AddWithCarry64 (get s 11) (~~~1) true).1).advancePC = _
  rw [subResult]

private theorem cmp4 (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 11) 44) s =
      if get s 11 = 0 then s.setPC (s.pc + 44) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq,ne_eq,ite_not]

private theorem branch4 (ha : admitted e m a) {s : State} (h : Ready e a 4 s)
    {tail : List Event}
    (next : ∀ t, Ready e a (if get s 11 = 0 then 15 else 5) t →
      t.mem = s.mem → (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e 4 :: tail) := by
  have v : Fragment e s (e.prog.evalInst (.cbz .W64 false (r 11) 44) s) (quiet e 4) :=
    one (s := s) (i := ⟨4,by decide⟩) ha.1 h.code h.running h.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  rw [cmp4] at v
  by_cases c : get s 11 = 0
  · rw [ite_eq_left c] at v next
    have H : Ready e a 15 (s.setPC (s.pc+44)) :=
      ⟨pcForward h.pc 44 (by decide),h.running,h.code,h.read,h.write,h.sp,h.fp,h.low,h.saved⟩
    obtain ⟨f,walk,ok⟩ := next _ H rfl (fun _ => rfl)
    exact ⟨f,v _ _ walk,ok⟩
  rw [ite_eq_right c] at v next
  have H : Ready e a 5 s.advancePC :=
    ⟨advancePcAt h.pc,h.running,h.code,h.read,h.write,h.sp,h.fp,h.low,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H rfl (fun _ => rfl)
  exact ⟨f,v _ _ walk,ok⟩

private theorem cmp9 (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 14) 8) s =
      if get s 14 = 0 then s.setPC (s.pc + 8) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq,ne_eq,ite_not]

private theorem branch9 (ha : admitted e m a) {s : State} (h : Ready e a 9 s)
    {tail : List Event}
    (next : ∀ t, Ready e a (if get s 14 = 0 then 11 else 10) t →
      t.mem = s.mem → (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e 9 :: tail) := by
  have v : Fragment e s (e.prog.evalInst (.cbz .W64 false (r 14) 8) s) (quiet e 9) :=
    one (s := s) (i := ⟨9,by decide⟩) ha.1 h.code h.running h.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  rw [cmp9] at v
  by_cases c : get s 14 = 0
  · rw [ite_eq_left c] at v next
    have H : Ready e a 11 (s.setPC (s.pc+8)) :=
      ⟨pcForward h.pc 8 (by decide),h.running,h.code,h.read,h.write,h.sp,h.fp,h.low,h.saved⟩
    obtain ⟨f,walk,ok⟩ := next _ H rfl (fun _ => rfl)
    exact ⟨f,v _ _ walk,ok⟩
  rw [ite_eq_right c] at v next
  have H : Ready e a 10 s.advancePC :=
    ⟨advancePcAt h.pc,h.running,h.code,h.read,h.write,h.sp,h.fp,h.low,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H rfl (fun _ => rfl)
  exact ⟨f,v _ _ walk,ok⟩

private theorem cmp15 (p : Program) (s : State) :
    p.evalInst (.cbz .W64 true (r 14) 12) s =
      if get s 14 ≠ 0 then s.setPC (s.pc + 12) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq,ne_eq,ite_not]

private theorem branch15 (ha : admitted e m a) {s : State} (h : Ready e a 15 s)
    {tail : List Event}
    (next : ∀ t, Ready e a (if get s 14 ≠ 0 then 18 else 16) t →
      t.mem = s.mem → (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e 15 :: tail) := by
  have v : Fragment e s (e.prog.evalInst (.cbz .W64 true (r 14) 12) s) (quiet e 15) :=
    one (s := s) (i := ⟨15,by decide⟩) ha.1 h.code h.running h.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  rw [cmp15] at v
  by_cases c : get s 14 ≠ 0
  · rw [ite_eq_left c] at v next
    have H : Ready e a 18 (s.setPC (s.pc+12)) :=
      ⟨pcForward h.pc 12 (by decide),h.running,h.code,h.read,h.write,h.sp,h.fp,h.low,h.saved⟩
    obtain ⟨f,walk,ok⟩ := next _ H rfl (fun _ => rfl)
    exact ⟨f,v _ _ walk,ok⟩
  rw [ite_eq_right c] at v next
  have H : Ready e a 16 s.advancePC :=
    ⟨advancePcAt h.pc,h.running,h.code,h.read,h.write,h.sp,h.fp,h.low,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H rfl (fun _ => rfl)
  exact ⟨f,v _ _ walk,ok⟩

private theorem jump (ha : admitted e m a) {s : State} (h : Ready e a i s)
    (j : Nat) (delta : BitVec 64) (hi : i < 22) (eq : instrs[i]! = .b delta)
    (dest : addr (4*i)+delta = addr (4*j))
    {tail : List Event}
    (next : ∀ t, Ready e a j t → t.mem = s.mem → (∀ k, get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e i :: tail) := by
  have v : Fragment e s (s.setPC (s.pc+delta)) (quiet e i) := by
    apply one (i := ⟨i,hi⟩) ha.1 h.code h.running h.pc
    all_goals simp only [eq]
    · rfl
    · rfl
    · rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have H : Ready e a j (s.setPC (s.pc+delta)) :=
    ⟨pcForward h.pc delta dest,h.running,h.code,h.read,h.write,h.sp,h.fp,h.low,h.saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H rfl (fun _ => rfl)
  exact ⟨f,v _ _ walk,ok⟩



private theorem inc (p : Program) (s : State) (d src : Nat) (v : BitVec 12) :
    p.evalInst (immOp .ADD d src v) s = (put s d (get s src + v.setWidth 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]

private def flag (write : Bool) : BitVec 64 := if write then 1 else 0

private def Chain (e : Env) (m : Lantern.Reference.Memory) (a : Args) (w : Bool)
    (i : Nat) (tail : List Event) :=
  ∀ s, Ready e a 4 s → Prefix m a (if w then i else 0) s.mem.read8 →
    get s 9 = addr (cell a.dst i) → get s 10 = addr (cell a.src i) →
    get s 11 = addr (a.count - i) → get s 14 = flag w → Runs e m a s tail

private def Updated (e : Env) (m : Lantern.Reference.Memory) (a : Args) (w : Bool)
    (i : Nat) (tail : List Event) :=
  ∀ s, Ready e a 11 s → Prefix m a (if w then i+1 else 0) s.mem.read8 →
    get s 9 = addr (cell a.dst i) → get s 10 = addr (cell a.src i) →
    get s 11 = addr (a.count - i) → get s 14 = flag w → Runs e m a s tail


variable {w : Bool} {tail : List Event}

private theorem sumStep (ha : admitted e m a) {s : State} (h : Ready e a 7 s)
    (l : get s 12 = addr (left m a i)) (rgt : get s 13 = addr (right m a i))
    (next : ∀ t, Ready e a (if 2^64 ≤ total m a i then 20 else 9) t →
      t.mem = s.mem → get t 12 = addr (total m a i) →
      (∀ k, k ≤ 15 → k ≠ 12 → get t k = get s k) → Runs e m a t tail) :
    Runs e m a s (quiet e 7 :: quiet e 8 :: tail) := by
  let ps := (AddWithCarry64 (get s 12) (get s 13) false).2
  let b := ((put s 12 (addr (total m a i))).setPState ps).advancePC
  have eq : e.prog.evalInst (regOp .ADDS (r 12) (r 12) (r 13)) s = b := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,
      addWithCarry64_false_res,b,ps,put,l,rgt]
    <;> rw [addrTotal]
  have pb : b.pc = pcAt e 8 := advancePcAt (s := (put s 12 _).setPState ps) h.pc
  have u : Fragment e s b (quiet e 7) :=
    one (s := s) (i := ⟨7,by decide⟩) ha.1 h.code h.running h.pc rfl rfl eq
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have v : Fragment e b (e.prog.evalInst (.bCond .CS 48) b) (quiet e 8) :=
    one (s := b) (i := ⟨8,by decide⟩) ha.1 h.code h.running pb rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pb,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .CS 48) b =
      if 2^64 ≤ total m a i then b.setPC (b.pc+48) else b.advancePC := by
    change (if ps.c then _ else _) = _
    have ll : left m a i < 2^64 := SeenSize.u64At_lt m _
    have rr : right m a i < 2^64 := SeenSize.u64At_lt m _
    simp only [ps,addWithCarry64_false_c,l,rgt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ll,
      Nat.mod_eq_of_lt rr,decide_eq_true_eq,total]
    rfl
  have value : get b 12 = addr (total m a i) := by
    simp only [b,getNext,getPS,getPutSame _ 12 _ (by decide)]
  have keep (k : Nat) (lo : k ≤ 15) (ne : k ≠ 12) : get b k = get s k := by
    simp only [b,getNext,getPS]
    apply getPutOther
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  have low : ∀ k, k ≤ 2 → get b k = get e.state k :=
    (advance h 12 (by decide) (addr (total m a i))).low
  have saved : ∀ k, 18 ≤ k → k ≤ 30 → get b k = get e.state k :=
    (advance h 12 (by decide) (addr (total m a i))).saved
  rw [branch] at v
  by_cases c : 2^64 ≤ total m a i
  · rw [ite_eq_left c] at v next
    have H : Ready e a 20 (b.setPC (b.pc+48)) :=
      ⟨pcForward pb 48 (by decide),h.running,h.code,h.read,h.write,h.sp,h.fp,low,saved⟩
    obtain ⟨f,walk,ok⟩ := next _ H rfl value keep
    exact ⟨f,u _ _ (v _ _ walk),ok⟩
  rw [ite_eq_right c] at v next
  have H : Ready e a 9 b.advancePC :=
    ⟨advancePcAt pb,h.running,h.code,h.read,h.write,h.sp,h.fp,low,saved⟩
  obtain ⟨f,walk,ok⟩ := next _ H rfl value keep
  exact ⟨f,u _ _ (v _ _ walk),ok⟩

private theorem resume (ha : admitted e m a) (lt : i < a.count)
    (next : Chain e m a w (i+1) tail) :
    Updated e m a w i (quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: tail) := by
  intro s11 H11 pre dst src cnt mode
  refine regStep ha H11 9 (by decide) (get s11 9 + 8) (by decide) rfl rfl (inc _ _ 9 9 8)
    (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩) ?_
  intro s12 H12 mem12 val12 keep12
  refine regStep ha H12 10 (by decide) (get s12 10 + 8) (by decide) rfl rfl (inc _ _ 10 10 8)
    (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩) ?_
  intro s13 H13 mem13 val13 keep13
  refine regStep ha H13 11 (by decide) (get s13 11 - 1) (by decide) rfl rfl (predStep _ _)
    (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩) ?_
  intro s14 H14 mem14 val14 keep14
  refine jump ha H14 4 (-40) (by decide) rfl (by decide) ?_
  intro s15 H15 mem15 keep15
  exact next s15 H15 (by rw [mem15,mem14,mem13,mem12];exact pre)
    (by rw [keep15,keep14 _ (by decide) (by decide),keep13 _ (by decide) (by decide),val12,dst,nextCell])
    (by rw [keep15,keep14 _ (by decide) (by decide),val13,keep12 _ (by decide) (by decide),src,nextCell])
    (by rw [keep15,val14,keep13 _ (by decide) (by decide),keep12 _ (by decide) (by decide),cnt,pred lt])
    (by rw [keep15,keep14 _ (by decide) (by decide),keep13 _ (by decide) (by decide),keep12 _ (by decide) (by decide),mode])

private theorem commit (ha : admitted e m a) (he : Entry m a) (lt : i < stop m a)
    (next : Chain e m a w (i+1) tail)
    {s9 : State} (H9 : Ready e a 9 s9)
    (pre : Prefix m a (if w then i else 0) s9.mem.read8)
    (dst : get s9 9 = addr (cell a.dst i)) (src : get s9 10 = addr (cell a.src i))
    (cnt : get s9 11 = addr (a.count - i)) (mode : get s9 14 = flag w)
    (sum : get s9 12 = addr (total m a i)) :
    Runs e m a s9 (after e a w i tail) := by
  have low := Nat.lt_of_lt_of_le lt (bound m a)
  unfold after
  dsimp only
  refine branch9 ha H9 ?_
  intro s10 H10 mem10 keep10
  cases w with
  | false =>
    rw [ite_eq_left (show get s9 14 = 0 from mode)] at H10
    exact resume ha low next s10 H10 (by rw [mem10];exact pre)
      ((keep10 _).trans dst) ((keep10 _).trans src) ((keep10 _).trans cnt) ((keep10 _).trans mode)
  | true =>
    rw [ite_eq_right (by rw [mode];decide)] at H10
    have loc : get s10 9 + 0 = addr (cell a.dst i) := by rw [keep10,dst];exact BitVec.add_zero _
    refine write ha H10 _ _ (he.dstFit low) (success m a lt) (he.dst low)
      (by decide) rfl rfl ?_ ?_ ?_
    · intro can
      change e.prog.evalInst (publish 12 9 0) s10 = _
      rw [storeStep _ _ _ _ _ (loc.symm ▸ can),loc,keep10,sum]
    · exact Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
    intro s11 H11 keep11 st
    rw [mem10] at st
    exact resume ha low next s11 H11 (Prefix.next pre he low st)
      (by rw [keep11,keep10,dst])
      (by rw [keep11,keep10,src])
      (by rw [keep11,keep10,cnt])
      (by rw [keep11,keep10,mode])


private theorem inspect (ha : admitted e m a) (he : Entry m a) (lt : i < a.count)
    (next : ∀ s, Ready e a (if 2^64 ≤ total m a i then 20 else 9) s →
      Prefix m a (if w then i else 0) s.mem.read8 →
      get s 9 = addr (cell a.dst i) → get s 10 = addr (cell a.src i) →
      get s 11 = addr (a.count - i) → get s 14 = flag w → get s 12 = addr (total m a i) →
      Runs e m a s tail) :
    Chain e m a w i (quiet e 4 :: readLog e 5 (cell a.dst i) :: readLog e 6 (cell a.src i) ::
      quiet e 7 :: quiet e 8 :: tail) := by
  intro s4 H4 pre dst src cnt mode
  obtain ⟨l,rgt⟩ := pre.access he lt (by split <;> omega)
  refine branch4 ha H4 ?_
  intro s5 H5 mem5 keep5
  have ne : get s4 11 ≠ 0 := by rw [cnt,ne_eq,he.remaining (Nat.le_of_lt lt)];omega
  rw [ite_eq_right ne] at H5
  refine putStep ha H5 12 (by decide) _ _
    (readStep ha H5 12 9 0 (cell a.dst i) (by decide) rfl
      (by rw [keep5,dst];exact BitVec.add_zero _)
      (fun _ hj => .inl (he.dst lt _ (addr_within_sub (he.dstFit lt) (by decide : 0+8 ≤ 8) hj)))) ?_
  intro s6 H6 mem6 val6 keep6
  refine putStep ha H6 13 (by decide) _ _
    (readStep ha H6 13 10 0 (cell a.src i) (by decide) rfl
      (by rw [keep6 _ (by decide) (by decide),keep5,src];exact BitVec.add_zero _)
      (fun _ hj => .inr (.inl (he.src lt _ (addr_within_sub (he.srcFit lt) (by decide : 0+8 ≤ 8) hj))))) ?_
  intro s7 H7 mem7 val7 keep7
  refine sumStep (i := i) ha H7 ?_ ?_ ?_
  · rw [keep7 _ (by decide) (by decide),val6,mem5];exact congrArg addr l
  · rw [val7,mem6,mem5];exact congrArg addr rgt
  intro t T mt sum keep
  exact next t T (by rw [mt,mem7,mem6,mem5];exact pre)
    (by rw [keep _ (by decide) (by decide),keep7 _ (by decide) (by decide),keep6 _ (by decide) (by decide),keep5,dst])
    (by rw [keep _ (by decide) (by decide),keep7 _ (by decide) (by decide),keep6 _ (by decide) (by decide),keep5,src])
    (by rw [keep _ (by decide) (by decide),keep7 _ (by decide) (by decide),keep6 _ (by decide) (by decide),keep5,cnt])
    (by rw [keep _ (by decide) (by decide),keep7 _ (by decide) (by decide),keep6 _ (by decide) (by decide),keep5,mode])
    sum

private theorem loop (ha : admitted e m a) (he : Entry m a) (n i : Nat) (le : i+n ≤ stop m a)
    (next : Chain e m a w (i+n) tail) : Chain e m a w i (scan e a w tail i n) := by
  induction n generalizing i with
  | zero => rw [scan];exact next
  | succ n ih =>
    have lt : i < stop m a := by omega
    rw [scan]
    refine inspect ha he (Nat.lt_of_lt_of_le lt (bound m a)) ?_
    intro s H pre dst src cnt mode sum
    rw [ite_eq_right (Nat.not_le.mpr (success m a lt))] at H
    rw [show i+(n+1) = i+1+n by omega] at next
    exact commit ha he lt (ih (i+1) (by omega) next) H pre dst src cnt mode sum

private theorem start (ha : admitted e m a) (he : Entry m a)
    (next : Chain e m a w 0 tail)
    {s1 : State} (H1 : Ready e a 1 s1) (mem : s1.mem.read8 = m)
    (mode : get s1 14 = flag w) (dst : get s1 0 = addr a.dst)
    (src : get s1 1 = addr a.src) (query : get s1 2 = addr a.query) :
    Runs e m a s1 (startLog e a tail) := by
  unfold startLog
  refine putStep ha H1 11 (by decide) _ _
    (readStep ha H1 11 2 0 a.query (by decide) rfl (by rw [query];exact BitVec.add_zero _)
      (fun _ hj => .inr (.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 8) hj)))) ?_
  intro s2 H2 mem2 val2 keep2
  refine regStep ha H2 9 (by decide) (get s2 0 + 24) (by decide) rfl rfl (inc _ _ 9 0 24)
    (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩) ?_
  intro s3 H3 mem3 val3 keep3
  refine regStep ha H3 10 (by decide) (get s3 1 + 24) (by decide) rfl rfl (inc _ _ 10 1 24)
    (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩) ?_
  intro s4 H4 mem4 val4 keep4
  exact next s4 H4
    (by rw [mem4,mem3,mem2,mem];simp only [ite_self];exact empty (fun _ => rfl))
    (by rw [keep4 _ (by decide) (by decide),val3,keep2 _ (by decide) (by decide),dst]
        exact (BitVec.ofNat_add ..).symm)
    (by rw [val4,keep3 _ (by decide) (by decide),keep2 _ (by decide) (by decide),src]
        exact (BitVec.ofNat_add ..).symm)
    (by rw [keep4 _ (by decide) (by decide),keep3 _ (by decide) (by decide),val2,mem,he.countEq,Nat.sub_zero])
    (by rw [keep4 _ (by decide) (by decide),keep3 _ (by decide) (by decide),keep2 _ (by decide) (by decide),mode])

private theorem finish (ha : admitted e m a) (he : Entry m a) (ok : stop m a = a.count) :
    Chain e m a true a.count (successLog e) := by
  intro s h pre dst src cnt mode
  unfold successLog
  refine branch4 ha h ?_
  intro b B mb kb
  have eq : get s 11 = 0 := by rw [cnt,Nat.sub_self];rfl
  rw [ite_eq_left eq] at B
  refine branch15 ha B ?_
  intro t T mt _
  have ne : get b 14 ≠ 0 := by rw [kb,mode];decide
  rw [ite_eq_left ne] at T
  apply done0 ha T
  · rw [mt,mb];exact Prefix.done pre ok
  · rw [mt,mb];exact Prefix.outside pre he (Nat.le_refl _)


private theorem suffix (ha : admitted e m a) (he : Entry m a) :
    Chain e m a false (stop m a) (suffixLog e a (stop m a)) := by
  unfold suffixLog
  by_cases ok : stop m a = a.count
  · rw [ite_eq_left ok,ok]
    intro s h pre dst src cnt mode
    refine branch4 ha h ?_
    intro b B mb kb
    have eq : get s 11 = 0 := by rw [cnt,Nat.sub_self];rfl
    rw [ite_eq_left eq] at B
    refine branch15 ha B ?_
    intro s16 H16 mem16 _
    have eq : get b 14 = 0 := by rw [kb,mode];rfl
    rw [ite_eq_right (fun h => h eq)] at H16
    refine regStep ha H16 14 (by decide) (1) (by decide) rfl rfl (movZStep _ _ 14 1)
      (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) ?_
    intro s17 H17 mem17 val17 keep17
    refine jump ha H17 1 (-64) (by decide) rfl (by decide) ?_
    intro t T mt keep
    have next : Chain e m a true 0 (scan e a true (successLog e) 0 a.count) :=
      loop ha he _ _ (by omega) (by rw [Nat.zero_add];exact finish ha he ok)
    exact start ha he next T (by rw [mt,mem17,mem16,mb];exact funext (Prefix.same pre))
      (by rw [keep,val17];rfl)
      ((T.low 0 (by decide)).trans (ha.2.argRegs 0 (by simp [argsList])))
      ((T.low 1 (by decide)).trans (ha.2.argRegs 1 (by simp [argsList])))
      ((T.low 2 (by decide)).trans (ha.2.argRegs 2 (by simp [argsList])))
  have := bound m a
  have lt : stop m a < a.count := by omega
  rw [ite_eq_right ok,failLog]
  refine inspect ha he lt ?_
  intro s H pre _ _ _ _ _
  rw [ite_eq_left (overflow m a lt)] at H
  exact done4 ha H (failResult lt (Prefix.same pre)) (fun q _ => Prefix.same pre q)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a)
    (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : Ready e a 0 s0 :=
    ⟨pc,ha.2.running,ha.2.loaded,ha.2.readPerm,fun q hw => (ha.2.writePerm q hw).2,
      rfl,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  unfold footprint
  refine regStep ha H0 14 (by decide) (0) (by decide) rfl rfl (movZStep _ _ 14 0)
    (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩) ?_
  intro s1 H1 mem1 val1 keep1
  have next : Chain e m a false 0 (scan e a false (suffixLog e a (stop m a)) 0 (stop m a)) :=
    loop ha he _ _ (by omega) (by rw [Nat.zero_add];exact suffix ha he)
  exact start ha he next H1 (by rw [mem1];exact funext ha.2.memory) val1
    ((H1.low 0 (by decide)).trans (ha.2.argRegs 0 (by simp [argsList])))
    ((H1.low 1 (by decide)).trans (ha.2.argRegs 1 (by simp [argsList])))
    ((H1.low 2 (by decide)).trans (ha.2.argRegs 2 (by simp [argsList])))

private def permitted (_m : Lantern.Reference.Memory) (a : Args) (x : DataAccess) : Prop :=
  ∀ j, j < x.bytes → if x.write then Within a.dst a.extent (x.address + addr j)
    else Readable a (x.address + addr j)

private structure Safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    permitted m a x
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, permitted m a x) :
    Safe e m a (⟨pcAt e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i : Nat) : Safe e m a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)



private theorem Safe.read {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i p : Nat) (ok : ∀ j, j < 8 → Readable a (addr p + addr j)) :
    Safe e m a (readLog e i p :: l) (fuel+1) := by
  apply h.add i [⟨false,addr p,8⟩]
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact ok

private theorem wordWithin {p j : Nat} (fit : Fits p 8) (hj : j < 8) :
    Within p 8 (addr p + addr j) :=
  addr_within_sub fit (by decide : 0+8 ≤ 8) hj


private theorem Safe.write {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e m a l fuel) (i p : Nat) (fit : Fits p 8) (ok : ∀ q, Within p 8 q → Within a.dst a.extent q) :
    Safe e m a (wr e i p :: l) (fuel+1) := by
  apply h.add i [⟨true,addr p,8⟩]
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  exact ok _ (wordWithin fit hj)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e m a (footprint e m a) (stepBound m a) := by
  have nil : Safe e m a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have start (t : List Event) (k : Nat) (h : Safe e m a t k) :
      Safe e m a (startLog e a t) (k+3) :=
    ((h.skip 3).skip 2).read 1 _ (fun _ hj => Or.inr (Or.inr (wordWithin he.queryFit hj)))
  have aux (w : Bool) (t : List Event) (k : Nat) (ht : Safe e m a t k) (n i : Nat)
      (le : i+n ≤ a.count) : Safe e m a (scan e a w t i n) (k+11*n) := by
    induction n generalizing i with
    | zero => rw [scan];exact ht
    | succ n ih =>
      have lt : i < a.count := by omega
      have dst : ∀ j, j < 8 → Readable a (addr (cell a.dst i)+addr j) :=
        fun j (hj : j < 8) => Or.inl (he.dst lt _ (wordWithin (he.dstFit lt) hj))
      have src : ∀ j, j < 8 → Readable a (addr (cell a.src i)+addr j) :=
        fun j (hj : j < 8) => Or.inr (Or.inl (he.src lt _ (wordWithin (he.srcFit lt) hj)))
      have h := (((((ih (i+1) (by omega)).skip 14).skip 13).skip 12).skip 11)
      rw [scan,after]
      cases w with
      | true =>
        have store := h.write 10 _ (he.dstFit lt) (he.dst lt)
        have done := ((((((store.skip 9).skip 8).skip 7).read 6 _ src).read 5 _ dst).skip 4)
        exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
      | false =>
        have done := ((((((h.skip 9).skip 8).skip 7).read 6 _ src).read 5 _ dst).skip 4)
        exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
  have le := bound m a
  have suffix : Safe e m a (suffixLog e a (stop m a)) (11*a.count+11) := by
    rw [suffixLog]
    split
    · have ok : Safe e m a (successLog e) 4 :=
        ((((nil.skip 19).skip 18).skip 15).skip 4)
      have done := (((((start _ _ (aux true _ _ ok a.count 0 (by omega))).skip 17).skip 16).skip 15).skip 4)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
    · have lt : stop m a < a.count := by omega
      have dst : ∀ j, j < 8 → Readable a (addr (cell a.dst (stop m a))+addr j) :=
        fun _ hj => Or.inl (he.dst lt _ (wordWithin (he.dstFit lt) hj))
      have src : ∀ j, j < 8 → Readable a (addr (cell a.src (stop m a))+addr j) :=
        fun _ hj => Or.inr (Or.inl (he.src lt _ (wordWithin (he.srcFit lt) hj)))
      have done := (((((((nil.skip 21).skip 20).skip 8).skip 7).read 6 _ src).read 5 _ dst).skip 4)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
  have done := (start _ _ (aux false _ _ suffix (stop m a) 0 (by omega))).skip 0
  exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by unfold stepBound;omega)⟩

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e m a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact hs.accesses x hx j (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,post,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨post, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun hn q _ => rollback post hn q, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (_he' : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have size := stopAgree he (m' := m₂) (fun p h => hm p h (fun n => n))
  have aux (w : Bool) (t : List Event) (n i : Nat) : scan e₁ a w t i n = scan e₂ a w t i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [scan,after,ih,readLog,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,startLog,suffixLog,failLog,successLog,aux,size,readLog,wr,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ he₂ hp hm
  have hs := (safety e₁ m₁ a he₁).silent
  have ht := (safety e₂ m₂ a he₂).silent
  generalize footprint e₁ m₁ a = l at hs same ⊢
  generalize footprint e₂ m₂ a = t at ht same ⊢
  have hd (w : Bool) : dataBytes e₁ w l = dataBytes e₂ w t := by
    simp only [same,dataBytes,stack,image,hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2.2.1]
  exact ⟨hd false,hd true,hs.trans ht.symm,
    rfl,congrArg List.length same⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.AddDeltas.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ he₂ hp hm)

private def sampleArgs : Args := ⟨0x2000038, 0x2100000, 0x2100080, 24, 24, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2000038 ∨ p.toNat = 0x2000040 ∨ p.toNat = 0x2100000 ∨ p.toNat = 0x2100008
  then 24 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 88 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.dst)).write 1 (addr sampleArgs.src)).write
      2 (addr sampleArgs.query)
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

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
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
      change Within sampleArgs.dst sampleArgs.extent q at hq
      simp only [Within,sampleArgs] at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 88 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Readable sampleArgs q at hq
      simp only [Readable,sampleArgs,Within] at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change Within sampleArgs.dst sampleArgs.extent q at hq
      simp only [Within,sampleArgs] at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.AddDeltas
