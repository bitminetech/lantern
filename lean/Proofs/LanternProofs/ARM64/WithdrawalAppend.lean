import LanternReference.WithdrawalAppend
import LanternModels.ARM64.lantern_append_withdrawalImage
import LanternModels.ARM64.lantern_append_address_withdrawalImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.WithdrawalAppend

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.WithdrawalAppend
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 23

abbrev words : Source → Array (BitVec 32)
  | .validator => lantern_append_withdrawal.words0
  | .address => lantern_append_address_withdrawal.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

open Lantern.Proofs.ARM64.lantern_seen_size (lsl lslStep)

private def readAddr (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.UnscaledOffset (r base) off)

private def finalPart (k : Source) : Instr :=
  .ldr .W32 .W32 false (r 9) (.Offset (r 3) (addr (k.skip+16)))

def instrs (k : Source) : Array Instr :=
  #[readField 9 1 0, immOp .ADD 10 9 1, .cbz .W64 false (r 10) 84,
    readField 10 0 16, regOp .ADD (r 11) (r 10) (r 10), regOp .ADD (r 11) (r 11) (r 10),
    lsl 11 11 4, regOp .ADD (r 11) (r 0) (r 11), publish 9 11 24,
    readField 9 2 0, publish 9 11 32, readAddr 9 3 (addr k.skip), publish 9 11 40,
    readAddr 9 3 (addr (k.skip+8)), publish 9 11 48,
    finalPart k, publish 9 11 56, readField 9 4 0, publish 9 11 64,
    immOp .ADD 10 10 1, publish 10 0 16, movZ 0 0, retInst, movZ 0 4, retInst]

theorem decoded (k : Source) (i : Fin 25) : decode (words k)[i.val]! = some (instrs k)[i.val]! := by cases k <;> decide +revert

def program (k : Source) (e : Env) : Program := .ofWords e.base (words k).toList

structure Image (k : Source) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 100
  prog : e.prog = program k e
  mkEvent : e.mkEvent = event

def admitted (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image k e ∧ Admissible (argsList a) 0 ((spec k).readable m a) ((spec k).writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine (k : Source) : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted k
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic


variable {k : Source}

private theorem fetch {e : Env} (h : Image k e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 25} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs k)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by cases k <;> exact i.isLt⟩]
  have ix : i.val < (words k).size := by cases k <;> exact i.isLt
  simpa only [getElem!_pos (words k) i.val ix] using decoded k i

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

private theorem codeAfterStore {e : Env} (h : Image k e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 100 := by
    rw [h.prog, program, ofWords_code_length]
    cases k <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 100 := hsize ▸ hi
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
    (ha : admitted k e m a) (p : Nat) : e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]


private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 25}
    (hi : Image k e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs k)[i.val]! = false)
    (noCall : isCall (instrs k)[i.val]! = false)
    (step : e.prog.evalInst (instrs k)[i.val]! s = t)
    (observed : event (instrs k)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs k)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

private theorem loadAddr (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (readAddr dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, readAddr, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  <;> rfl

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

def tailLog (k : Source) (e : Env) (a : Args) :=
  [rd e 3 (countPtr a) 8,quiet e 4,quiet e 5,quiet e 6,quiet e 7,wr e 8 (dst a),
    rd e 9 a.validatorIndex 8,wr e 10 (dst a+8),rd e 11 (src k a) 8,wr e 12 (dst a+16),
    rd e 13 (src k a+8) 8,wr e 14 (dst a+24),rd e 15 (src k a+16) 4,wr e 16 (dst a+32),
    rd e 17 a.amount 8,wr e 18 (dst a+40),quiet e 19,wr e 20 (countPtr a),quiet e 21,quiet e 22]

def footprint (k : Source) (e : Env) (a : Args) :=
  rd e 0 a.index 8 :: quiet e 1 :: quiet e 2 ::
    if a.number+1 < 2^64 then tailLog k e a else [quiet e 23,quiet e 24]

private theorem loadLast (p : Program) (s : State) (k : Source)
    (hc : s.mem.canRead (get s 3 + addr (k.skip+16)) 4 = true) :
    p.evalInst (finalPart k) s =
      (put s 9 ((s.mem.read32 (get s 3 + addr (k.skip+16))).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 3#5) + addr (k.skip+16)) 4 = true at hc
  simp [Program.evalInst,execInstWithSvc,finalPart,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg,put,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  <;> rfl

private theorem branch (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 10) 84) s =
    if get s 10 = 0 then s.setPC (s.pc+84) else s.advancePC := by
  change _ = if s.readReg64 (r 10) = 0#64 then _ else _
  simp [Program.evalInst,execInstWithSvc,State.readReg]
  <;> rfl

private theorem canRead4_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem read32_toNat_eq_u32At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read32 (addr a)).toNat = u32At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read32, u32At, readLE]
  rw [bv8_append_toNat,bv8_append_toNat,bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3]
  omega

private structure Ready (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (n i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  loaded : e.prog.CodeLoaded s.mem
  args : ∀ j, j < 5 → get s j = get e.state j
  read : ∀ p, Readable k a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  filled : Filled k m a n s.mem.read8

private def Runs (k : Source) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine k).returned e f ∧
    (spec k).result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬Writable a p → f.mem.read8 p = m p)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {n i : Nat}

private theorem Ready.advance (h : Ready k e m a n i s) (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 11)
    (v : BitVec 64) : Ready k e m a n (i+1) (put s j v).advancePC := by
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

private theorem register (ha : admitted k e m a) (h : Ready k e m a n i s) (bound : i < 25)
    (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 11) (v : BitVec 64)
    (nr : isReturn (instrs k)[i]! = false) (nc : isCall (instrs k)[i]! = false)
    (cpu : e.prog.evalInst (instrs k)[i]! s = (put s j v).advancePC)
    (acc : List DataAccess)
    (obs : event (instrs k)[i]! s = ⟨pcAt e i,e.state.sp,acc,none⟩)
    (log : List Event) (next : ∀ t, Ready k e m a n (i+1) t → t.mem = s.mem → get t j = v →
      (∀ b, b < 31 → b ≠ j → get t b = get s b) → Runs k e m a t log) :
    Runs k e m a s (⟨pcAt e i,e.state.sp,acc,none⟩::log) := by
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

private theorem store (ha : admitted k e m a) (he : Entry k m a) (h : Ready k e m a n i s)
    (hn : n < 6) (hi : i < 25) (fetchOp : (instrs k)[i]! = publish 9 11 (addr (24+n*8)))
    (ptr : get s 11 = addr (base a)) (val : get s 9 = addr (value k m a n))
    (log : List Event)
    (next : ∀ t, Ready k e m a (n+1) (i+1) t → (∀ j, get t j = get s j) → Runs k e m a t log) :
    Runs k e m a s (wr e i (dst a+n*8)::log) := by
  let v := addr (value k m a n)
  let post := s.mem.write64 (addr (dst a+n*8)) v
  let t := (s.setMem post).advancePC
  have hf := he.wordFit hn
  have dest : get s 11 + addr (24+n*8) = addr (dst a+n*8) := by
    rw [ptr,← BitVec.ofNat_add,← Nat.add_assoc]
  have perm : s.mem.canWrite (get s 11 + addr (24+n*8)) 8 = true := by
    rw [dest]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (offsetWrite hn
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  have step : Fragment e s t (wr e i (dst a+n*8)) := by
    apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals rw [fetchOp]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ perm,dest,val]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) dest,rfl⟩
  have ht : Ready k e m a (n+1) (i+1) t := by
    refine ⟨advancePcAt (s := s.setMem post) h.pc,h.running,h.sp,h.fp,h.saved,?_,h.args,?_,?_,?_⟩
    · exact codeAfterStore ha.1 hf v (fun q hq => ha.2.dataApart q (offsetWrite hn hq)) h.loaded
    · intro p hp
      have hr := h.read p hp
      change post.canRead p 1 = true
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hl : s.mem.isLazyFree p = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr (dst a+n*8)) p v hl]
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp
    · exact h.filled.next (m'' := post.read8) he hn
        ⟨value_lt he _,(readLE_write64 s.mem _ v hf).trans (Nat.mod_eq_of_lt (value_lt he n))⟩
        (read8_write64_outside s.mem _ hf v)
  obtain ⟨f,walk,rest⟩ := next t ht (fun _ => rfl)
  exact ⟨f,step _ _ walk,rest⟩

private theorem Ready.arg (h : Ready k e m a n i s) (ha : admitted k e m a) (j : Nat)
    (hj : j < 5) : get s j = addr ((argsList a)[j]'hj) :=
  (h.args j hj).trans (ha.2.argRegs j hj)

private theorem Ready.readWord (h : Ready k e m a n i s) {p : Nat}
    (fit : Fits p 8) (allow : ∀ q, Within p 8 q → Readable k a q) :
    s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  refine ⟨canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (allow _ (addr_within_sub fit
    (by decide : 0+8 ≤ 8) hj))),?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]

private theorem within4 {base off j len : Nat} (fit : Fits base len) (lim : off + 4 ≤ len)
    (hj : j < 4) : Within base len (addr (base+off)+BitVec.ofNat 64 j) := by
  unfold Fits at fit
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : base+off+j < 2^64)]
  omega

private theorem Ready.readPart (h : Ready k e m a n i s) (he : Entry k m a) :
    s.mem.canRead (addr (src k a+16)) 4 = true ∧
    (s.mem.read32 (addr (src k a+16))).zeroExtend 64 = addr (value k m a 4) := by
  refine ⟨canRead4_of_canRead1 _ _ (fun _ hj => h.read _ (Or.inr (Or.inr (Or.inr (Or.inl
    (within4 he.srcFit (by decide : 16+4 ≤ 20) hj)))))),?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold BitVec.zeroExtend
  rw [BitVec.toNat_setWidth,read32_toNat_eq_u32At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat]
  exact congrArg (· % 2^64) (h.filled.readSrc he (by decide : 16+4 ≤ 20))

private theorem done (ha : admitted k e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 25)
    (hz : (instrs k)[i]! = movZ 0 status) (hr : (instrs k)[i+1]! = retInst)
    (s : State) (ps : s.pc = pcAt e i) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j)
    (hc : e.prog.CodeLoaded s.mem)
    (post : Result k m a (status.zeroExtend 64).toNat s.mem.read8 ∧
      (∀ p, ¬Writable a p → s.mem.read8 p = m p)) :
    Runs k e m a s [quiet e i,quiet e (i+1)] := by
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

private theorem finish (ha : admitted k e m a) (he : Entry k m a) (ok : a.number+1 < 2^64)
    (h : Ready k e m a 6 20 s) (len : get s 10 = addr (a.count+1)) :
    Runs k e m a s [wr e 20 (countPtr a),quiet e 21,quiet e 22] := by
  let v := addr (a.count+1)
  let post := s.mem.write64 (addr (countPtr a)) v
  let t := (s.setMem post).advancePC
  have ptr : get s 0 + 16 = addr (countPtr a) := by
    rw [show get s 0 = addr a.list from h.arg ha 0 (by decide)]
    exact (BitVec.ofNat_add ..).symm
  have perm : s.mem.canWrite (get s 0 + 16) 8 = true := by
    rw [ptr]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (Or.inl
      (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) hj)))
  have step : Fragment e s t (wr e 20 (countPtr a)) := by
    apply one (i := ⟨20,by decide⟩) ha.1 h.loaded h.running h.pc rfl rfl
    · change e.prog.evalInst (publish 10 0 16) s = _
      rw [storeStep _ _ _ _ _ perm,ptr,len]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  have loaded : e.prog.CodeLoaded post :=
    codeAfterStore ha.1 he.countFit v (fun q hq => ha.2.dataApart q (Or.inl hq)) h.loaded
  have result := h.filled.finish (m'' := post.read8) he ok
    ⟨he.countLt,(readLE_write64 s.mem _ v he.countFit).trans (Nat.mod_eq_of_lt he.countLt)⟩
    (read8_write64_outside s.mem _ he.countFit v)
  obtain ⟨f,walk,rest⟩ := done ha 21 0 (by decide) rfl rfl t
    (advancePcAt (s := s.setMem post) h.pc) h.running h.sp h.fp h.saved loaded result
  exact ⟨f,step _ _ walk,rest⟩

private theorem rows (ha : admitted k e m a) (he : Entry k m a) (ok : a.number+1 < 2^64)
    {s8 : State} (H8 : Ready k e m a 0 8 s8) (num : get s8 9 = addr a.number)
    (len : get s8 10 = addr a.count) (ptr : get s8 11 = addr (base a)) :
    Runs k e m a s8 ((tailLog k e a).drop 5) := by
  refine store ha he H8 (by decide) (by decide) rfl ptr num _ ?_
  intro s9 H9 keep9
  have ptr9 : get s9 2 + addr (0) = addr (a.validatorIndex) := by
    rw [show get s9 2 = addr a.validatorIndex from H9.arg ha 2 (by decide),← BitVec.ofNat_add]
    <;> rfl
  have read9 := H9.readWord (p := a.validatorIndex) (he.validatorFit) (fun _ hp => Or.inr (Or.inr (Or.inl hp)))
  refine register ha H9 (by decide) 9 (by decide) (by decide) (addr (value k m a 1)) rfl rfl ?_
    [⟨false,addr (a.validatorIndex),8⟩] (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr9,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 2 (addr (0))) s9 = _
    rw [loadField _ _ _ _ _ (by rw [ptr9];exact read9.1),ptr9,read9.2]
    have wordEq : u64At s9.mem.read8 (a.validatorIndex) = value k m a 1 := H9.filled.read he he.validatorFit he.validatorApart
    rw [wordEq]
  intro s10 H10 _ val10 keep10
  have ptr10 : get s10 11 = addr (base a) := by rw [keep10 11 (by decide) (by decide),keep9,ptr]
  refine store ha he H10 (by decide) (by decide) rfl ptr10 val10 _ ?_
  intro s11 H11 keep11
  have ptr11 : get s11 3 + addr (k.skip) = addr (src k a) := by
    rw [show get s11 3 = addr a.source from H11.arg ha 3 (by decide),← BitVec.ofNat_add]
    <;> rfl
  have read11 := H11.readWord (p := src k a) (by have := he.srcFit;unfold Fits at this ⊢;omega) (fun p hp => Or.inr (Or.inr (Or.inr (Or.inl (by unfold Within at *;omega)))))
  refine register ha H11 (by decide) 9 (by decide) (by decide) (addr (value k m a 2)) rfl rfl ?_
    [⟨false,addr (src k a),8⟩] (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr11,rfl⟩) _ ?_
  · change e.prog.evalInst (readAddr 9 3 (addr (k.skip))) s11 = _
    rw [loadAddr _ _ _ _ _ (by rw [ptr11];exact read11.1),ptr11,read11.2]
    have wordEq : u64At s11.mem.read8 (src k a) = value k m a 2 := H11.filled.readSrc he (by decide : 0+8 ≤ 20)
    rw [wordEq]
  intro s12 H12 _ val12 keep12
  have ptr12 : get s12 11 = addr (base a) := by rw [keep12 11 (by decide) (by decide),keep11,ptr10]
  refine store ha he H12 (by decide) (by decide) rfl ptr12 val12 _ ?_
  intro s13 H13 keep13
  have ptr13 : get s13 3 + addr (k.skip+8) = addr (src k a+8) := by
    rw [show get s13 3 = addr a.source from H13.arg ha 3 (by decide),← BitVec.ofNat_add]
    unfold src;rw [Nat.add_assoc]
  have read13 := H13.readWord (p := src k a+8) (by have := he.srcFit;unfold Fits at this ⊢;omega) (fun p hp => Or.inr (Or.inr (Or.inr (Or.inl (by unfold Within at *;omega)))))
  refine register ha H13 (by decide) 9 (by decide) (by decide) (addr (value k m a 3)) rfl rfl ?_
    [⟨false,addr (src k a+8),8⟩] (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr13,rfl⟩) _ ?_
  · change e.prog.evalInst (readAddr 9 3 (addr (k.skip+8))) s13 = _
    rw [loadAddr _ _ _ _ _ (by rw [ptr13];exact read13.1),ptr13,read13.2]
    have wordEq : u64At s13.mem.read8 (src k a+8) = value k m a 3 := H13.filled.readSrc he (by decide : 8+8 ≤ 20)
    rw [wordEq]
  intro s14 H14 _ val14 keep14
  have ptr14 : get s14 11 = addr (base a) := by rw [keep14 11 (by decide) (by decide),keep13,ptr12]
  refine store ha he H14 (by decide) (by decide) rfl ptr14 val14 _ ?_
  intro s15 H15 keep15
  have ptr15 : get s15 3 + addr (k.skip+16) = addr (src k a+16) := by
    rw [show get s15 3 = addr a.source from H15.arg ha 3 (by decide),← BitVec.ofNat_add]
    unfold src;rw [Nat.add_assoc]
  have read15 := H15.readPart he
  refine register ha H15 (by decide) 9 (by decide) (by decide) (addr (value k m a 4)) rfl rfl ?_
    [⟨false,addr (src k a+16),4⟩] (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,congrArg (fun p => [DataAccess.mk false p 4]) ptr15,rfl⟩) _ ?_
  · change e.prog.evalInst (finalPart k) s15 = _
    rw [loadLast _ _ _ (by rw [ptr15];exact read15.1),ptr15,read15.2]
  intro s16 H16 _ val16 keep16
  have ptr16 : get s16 11 = addr (base a) := by rw [keep16 11 (by decide) (by decide),keep15,ptr14]
  refine store ha he H16 (by decide) (by decide) rfl ptr16 val16 _ ?_
  intro s17 H17 keep17
  have ptr17 : get s17 4 + addr (0) = addr (a.amount) := by
    rw [show get s17 4 = addr a.amount from H17.arg ha 4 (by decide),← BitVec.ofNat_add]
    <;> rfl
  have read17 := H17.readWord (p := a.amount) (he.amountFit) (fun _ hp => Or.inr (Or.inr (Or.inr (Or.inr hp))))
  refine register ha H17 (by decide) 9 (by decide) (by decide) (addr (value k m a 5)) rfl rfl ?_
    [⟨false,addr (a.amount),8⟩] (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr17,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 4 (addr (0))) s17 = _
    rw [loadField _ _ _ _ _ (by rw [ptr17];exact read17.1),ptr17,read17.2]
    have wordEq : u64At s17.mem.read8 (a.amount) = value k m a 5 := H17.filled.read he he.amountFit he.amountApart
    rw [wordEq]
  intro s18 H18 _ val18 keep18
  have ptr18 : get s18 11 = addr (base a) := by rw [keep18 11 (by decide) (by decide),keep17,ptr16]
  refine store ha he H18 (by decide) (by decide) rfl ptr18 val18 _ ?_
  intro s19 H19 keep19
  have count : get s19 10 = addr a.count := by
    rw [keep19,
      keep18 10 (by decide) (by decide),
      keep17,
      keep16 10 (by decide) (by decide),
      keep15,
      keep14 10 (by decide) (by decide),
      keep13,
      keep12 10 (by decide) (by decide),
      keep11,
      keep10 10 (by decide) (by decide),
      keep9,len]
  refine register ha H19 (by decide) 10 (by decide) (by decide) (addr (a.count+1)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 10 10 1) s19 = _
    rw [incStep,count]
    unfold addr;rw [BitVec.ofNat_add];rfl
  intro s20 H20 _ val20 keep20
  exact finish ha he ok H20 val20

private theorem normal (ha : admitted k e m a) (he : Entry k m a) (ok : a.number+1 < 2^64)
    {s3 : State} (H3 : Ready k e m a 0 3 s3) (num : get s3 9 = addr a.number)
    (mem : s3.mem = e.state.mem) : Runs k e m a s3 (tailLog k e a) := by
  have ptr3 : get s3 0 + addr (16) = addr (countPtr a) := by
    rw [show get s3 0 = addr a.list from H3.arg ha 0 (by decide),← BitVec.ofNat_add]
    <;> rfl
  have read3 := H3.readWord (p := countPtr a) (he.countFit) (fun _ hp => Or.inl hp)
  refine register ha H3 (by decide) 10 (by decide) (by decide) (addr (a.count)) rfl rfl ?_
    [⟨false,addr (countPtr a),8⟩] (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr3,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 0 (addr (16))) s3 = _
    rw [loadField _ _ _ _ _ (by rw [ptr3];exact read3.1),ptr3,read3.2]
    have wordEq : u64At s3.mem.read8 (countPtr a) = a.count := by
      rw [mem,show e.state.mem.read8 = m from funext ha.2.memory,he.countEq]
    rw [wordEq]
  intro s4 H4 _ val4 keep4
  refine register ha H4 (by decide) 11 (by decide) (by decide) (get s4 10 + get s4 10) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩) _ ?_
  · exact addRegStep _ _ _ _ _
  intro s5 H5 _ val5 keep5
  refine register ha H5 (by decide) 11 (by decide) (by decide) (get s5 11 + get s5 10) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) _ ?_
  · exact addRegStep _ _ _ _ _
  intro s6 H6 _ val6 keep6
  refine register ha H6 (by decide) 11 (by decide) (by decide) (get s6 11 <<< 4) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) _ ?_
  · exact lslStep _ _ _ _ _ (by decide) (by decide)
  intro s7 H7 _ val7 keep7
  refine register ha H7 (by decide) 11 (by decide) (by decide) (get s7 0 + get s7 11) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) _ ?_
  · exact addRegStep _ _ _ _ _
  intro s8 H8 _ val8 keep8

  apply rows ha he ok H8
  · rw [keep8 9 (by decide) (by decide),keep7 9 (by decide) (by decide),
      keep6 9 (by decide) (by decide),keep5 9 (by decide) (by decide),keep4 9 (by decide) (by decide),num]
  · rw [keep8 10 (by decide) (by decide),keep7 10 (by decide) (by decide),
      keep6 10 (by decide) (by decide),keep5 10 (by decide) (by decide),val4]
  · rw [val8,show get s7 0 = addr a.list from H7.arg ha 0 (by decide),
      val7,val6,val5,keep5 10 (by decide) (by decide),val4,base_eq]

theorem execution (ha : admitted k e m a) (he : Entry k m a) :
    Runs k e m a e.state (footprint k e a) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready k e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2,initial k a h.memory⟩
  have ptr0 : get s0 1 + addr (0) = addr (a.index) := by
    rw [show get s0 1 = addr a.index from H0.arg ha 1 (by decide),← BitVec.ofNat_add]
    <;> rfl
  have read0 := H0.readWord (p := a.index) (he.indexFit) (fun _ hp => Or.inr (Or.inl hp))
  refine register ha H0 (by decide) 9 (by decide) (by decide) (addr (a.number)) rfl rfl ?_
    [⟨false,addr (a.index),8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 1 (addr (0))) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2]
    have wordEq : u64At s0.mem.read8 (a.index) = a.number := by
      rw [show s0.mem.read8 = m from funext h.memory,he.indexEq]
    rw [wordEq]
  intro s1 H1 mem1 val1 keep1
  refine register ha H1 (by decide) 10 (by decide) (by decide) (addr (a.number+1)) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 10 9 1) s1 = _
    rw [incStep,val1]
    unfold addr;rw [BitVec.ofNat_add];rfl
  intro s2 H2 mem2 val2 keep2

  have step : Fragment e s2 (e.prog.evalInst (.cbz .W64 false (r 10) 84) s2) (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) ha.1 H2.loaded H2.running H2.pc rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  rw [branch,val2] at step
  have mem : s2.mem = e.state.mem := mem2.trans mem1
  change Runs k e m a s2 (quiet e 2 :: if a.number+1 < 2^64 then tailLog k e a else [quiet e 23,quiet e 24])
  have lt := he.numberLt
  by_cases ok : a.number+1 < 2^64
  · have nz : addr (a.number+1) ≠ 0 := by
      intro hx
      have := congrArg BitVec.toNat hx
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok] at this
      change a.number+1 = 0 at this
      omega
    rw [ite_eq_right nz] at step
    rw [ite_eq_left ok]
    have H3 : Ready k e m a 0 3 s2.advancePC :=
      ⟨advancePcAt H2.pc,H2.running,H2.sp,H2.fp,H2.saved,H2.loaded,H2.args,H2.read,H2.write,H2.filled⟩
    obtain ⟨f,walk,rest⟩ := normal ha he ok H3 (by rw [getNext,keep2 9 (by decide) (by decide),val1]) mem
    exact ⟨f,step _ _ walk,rest⟩
  · have z : addr (a.number+1) = 0 := by rw [show a.number+1 = 2^64 by omega];rfl
    rw [ite_eq_left z] at step
    rw [ite_eq_right ok]
    let s3 := s2.setPC (s2.pc+84)
    have pc : s3.pc = pcAt e 23 := by
      change s2.pc+84 = _
      rw [H2.pc]
      unfold pcAt
      rw [BitVec.add_assoc]
      rfl
    have same : s3.mem.read8 = m := by change s2.mem.read8 = _;rw [mem];exact funext h.memory
    obtain ⟨f,walk,rest⟩ := done ha 23 4 (by decide) rfl rfl s3 pc H2.running H2.sp H2.fp H2.saved
      H2.loaded (by rw [same];exact ⟨overflow he ok,fun _ _ => rfl⟩)
    exact ⟨f,step _ _ walk,rest⟩

private theorem access (e : Env) (he : Entry k m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint k e a)) :
    if w then (spec k).writable m a q else (spec k).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  unfold footprint at hx
  split at hx
  ·
    change x ∈ [⟨false,addr (a.index),8⟩, ⟨false,addr (countPtr a),8⟩,
    ⟨true,addr (dst a+0),8⟩, ⟨false,addr (a.validatorIndex),8⟩,
    ⟨true,addr (dst a+8),8⟩, ⟨false,addr (src k a+0),8⟩,
    ⟨true,addr (dst a+16),8⟩, ⟨false,addr (src k a+8),8⟩,
    ⟨true,addr (dst a+24),8⟩, ⟨false,addr (src k a+16),4⟩,
    ⟨true,addr (dst a+32),8⟩, ⟨false,addr (a.amount),8⟩,
    ⟨true,addr (dst a+40),8⟩, ⟨true,addr (countPtr a),8⟩] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inl (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 0+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inl (addr_within_sub he.validatorFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 8+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (addr_within_sub he.srcFit (by decide : 0+8 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 16+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (addr_within_sub he.srcFit (by decide : 8+8 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 24+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inl (within4 he.srcFit (by decide : 16+4 ≤ 20) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 32+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inr (Or.inr (Or.inr (addr_within_sub he.amountFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (addr_within_sub he.outFit (by decide : 40+8 ≤ 48) (List.mem_range.mp hj))
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inl (addr_within_sub he.countFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  ·
    change x ∈ [⟨false,addr (a.index),8⟩] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact Or.inr (Or.inl (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))

theorem equal (k : Source) : (spec k).Equal .arm64 stepBound (machine k) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution ha he
  refine ⟨⟨t, project e t (footprint k e a), footprint k e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => frame q hq,

    fun hn q _ => congrFun (Result.rollback postOk hn) q, fun _ => rfl, ?_, ?_, ?_, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e (footprint k e a) at hc
    unfold footprint at hc
    split at hc <;> exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint k e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    unfold footprint at hev
    split at hev <;> simp only [tailLog,List.mem_cons,List.not_mem_nil,or_false] at hev <;>
      repeat' first | rfl | rcases hev with rfl | hev
  · change (footprint k e a).length ≤ 23
    unfold footprint
    split
    · exact Nat.le_refl 23
    · exact (by decide : 5 ≤ 23)

theorem publicTrace (k : Source) : (spec k).PublicTrace (machine k) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint k e₁ a) = dataBytes e₂ w (footprint k e₂ a) := by
    simp only [dataBytes, footprint, tailLog, quiet, rd, wr, pcAt, stack, image, hb, hz, hk, hs]
  refine ⟨hd false,hd true,?_,?_,?_⟩ <;> unfold footprint <;> split <;> rfl

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace (k : Source) := Lantern.Reference.WithdrawalAppend.ControlTrace k (machine k) controlExecution

theorem controlTrace (k : Source) : ControlTrace k := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, tailLog, quiet, rd, wr, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2000000, 0x2100000, 0x2100008, 0x2200000, 0x2100010, 72, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg (k : Source) : Program := .ofWords sampleBase (words k).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem (k : Source) : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 100 then
    some (some Perm.rx, (sampleProg k).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv (k : Source) : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((((RegFile.empty).write 0 (addr sampleArgs.list)).write 1 (addr sampleArgs.index)).write 2 (addr sampleArgs.validatorIndex)).write 3 (addr sampleArgs.source)).write 4 (addr sampleArgs.amount)
    mem := (sampleMem k)
    status := .Running
  }
  prog := (sampleProg k)
  base := sampleBase
  textBytes := 100
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded (k : Source) : (sampleProg k).CodeLoaded (sampleMem k) := by
  unfold Program.CodeLoaded
  refine ⟨by cases k <;> decide, by cases k <;> decide, ?_⟩
  intro i hi
  have hi100 : i < 100 := by cases k <;> exact hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem k).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg k).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 100),
      getElem!_pos (sampleProg k).code i hi]
  change (sampleMem k).read8 (sampleBase + addr i) = _ ∧ (sampleMem k).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem k).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (k : Source) (q : Lantern.Reference.Address) (hq : 0x37b040 + 100 ≤ q.toNat) :
    (sampleMem k).canRead q 1 = true ∧ (sampleMem k).canWrite q 1 = true := by
  have hc : (sampleMem k).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 100 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 100))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity (k : Source) : ∃ e m a, (spec k).entry m a ∧ (machine k).admissible e m a := by
  refine ⟨(sampleEnv k), (sampleMem k).read8, sampleArgs, ?_, ?_⟩
  · change Entry k (sampleMem k).read8 sampleArgs
    cases k <;> constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩,
      { loaded := (sampleLoaded k)
        placed := by cases k <;> decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by cases k <;> decide
        stackBytes := rfl
        stackRoom := by cases k <;> decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _ + 5 => change _ < 5 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change Writable sampleArgs q at hq
      unfold Writable countPtr dst base Within sampleArgs at hq
      dsimp only at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 100 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Readable k sampleArgs q at hq
      unfold Readable countPtr src Within sampleArgs at hq
      dsimp only at hq
      exact ((samplePerm k) q (by omega)).1
    · intro q hq
      change Writable sampleArgs q at hq
      unfold Writable countPtr dst base Within sampleArgs at hq
      dsimp only at hq
      exact (samplePerm k) q (by omega)

end Lantern.ARM64.WithdrawalAppend
