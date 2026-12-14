import LanternReference.GetMaxPayloadGasLimit
import LanternReference.AppSpace
import LanternModels.ARM64.lantern_app_spaceImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.AppSpace

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppSpace
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 14*a.count+8

abbrev words := lantern_app_space.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)
private def publish : Instr := .str .X64 (r 3) (.Offset (r 2) 0)

private abbrev check (k : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr (r 9) k false

def instrs : Array Instr :=
  #[field 3 1 0, field 4 1 8, regOp .ADD (r 0) (r 0) (r 3),
    regOp .SUBS .xzr (r 3) (r 4), .bCond .EQ 52, octet 9 0,
    check 32, .bCond .EQ 28, check 9, .bCond .EQ 20, check 10, .bCond .EQ 12,
    check 13, .bCond .NE 16, immOp .ADD 0 0 1, immOp .ADD 3 3 1, .b (-52),
    publish, movZ 0 0, retInst]

theorem decoded (i : Fin 20) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 80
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 20} (pc : s.pc = pcAt e i.val) :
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

private theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 2) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 3))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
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


private structure Ready (e : Env) (a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : s.mem = e.state.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  out : get s 2 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def finishLog (e : Env) (a : Args) : List Event :=
  [⟨pcAt e 17,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 18, quiet e 19]

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    (get f 0).toNat = Status.OK ∧ HoldsU64 f.mem.read8 a.out n ∧
    (∀ p, ¬contract.writable m a p → f.mem.read8 p = m p)

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 17 b)
    (n : Nat) (bound : n < 2^64) (index : get b 3 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 18 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 19 := advancePcAt (s := put c 0 0) pc
  have out := h.out
  have store : e.prog.evalInst publish b = c := by
    have perm : b.mem.canWrite (get b 2) 8 = true := by
      rw [out,show b.mem = e.state.mem from h.mem]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _
        (addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) hj)).2)
    rw [storeStep _ _ perm,out,show b.mem = e.state.mem from h.mem,
      index]
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨19,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 19 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 17,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨17,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 18) :=
    one (s := c) (i := ⟨18,by decide⟩) ha.1 loaded' h.running pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,second _ _ (third _ _ done),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rfl
  · have value : val.toNat = n := Nat.mod_eq_of_lt bound
    rw [← value]
    exact ⟨val.isLt,readLE_write64 e.state.mem a.out val he.outFits⟩
  · intro q hq
    change (e.state.mem.write64 (addr a.out) val).read8 q = _
    rw [read8_write64_outside _ _ he.outFits _ _ hq,ha.2.memory]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,1⟩],none⟩


def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) : Nat → List Event
  | 0 => quiet e 3 :: quiet e 4 :: finishLog e a
  | n+1 =>
    let more := quiet e 14 :: quiet e 15 :: quiet e 16 :: scan e m a (i+1) n
    quiet e 3 :: quiet e 4 :: byteLog e 5 (a.left+i) ::
      quiet e 6 :: quiet e 7 :: (if tag m a i = 32 then more else
      quiet e 8 :: quiet e 9 :: (if tag m a i = 9 then more else
      quiet e 10 :: quiet e 11 :: (if tag m a i = 10 then more else
      quiet e 12 :: quiet e 13 :: (if tag m a i = 13 then more else finishLog e a))))

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 0 a.query :: readLog e 1 (a.query+8) :: quiet e 2 ::
  scan e m a a.start (a.count-a.start)

private theorem Ready.update {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (j : Nat) (v : BitVec 64) (small : j < 18) (ne : 2#5 ≠ BitVec.ofNat 5 j) :
    Ready e a (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
  · rw [getNext,getPutOther _ _ _ _ ne,h.out]
  · intro k lo hi
    rw [getNext,getPutOther _ _ _ _ (apartReg lo hi small),h.saved k lo hi]

private theorem Ready.jump {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (j : Nat) (off : BitVec 64) (ok : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc+off)) :=
  ⟨pcForward h.pc off ok,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem loadOctet (p : Program) (s : State) (dst base : Nat)
    (hc : s.mem.canRead (get s base) 1 = true) :
    p.evalInst (octet dst base) s =
      (put s dst ((s.mem.read8 (get s base)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base))) 1 = true at hc
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,hc,State.writeReg]
  rfl

private theorem incStep (p : Program) (s : State) (j : Nat) :
    p.evalInst (immOp .ADD j j 1) s = (put s j (get s j + 1)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
    State.readReg,addWithCarry64_false_res]

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  rw [← condEQ]
  rfl

private theorem byteWithin {p n i : Nat} (h : Fits p n) (hi : i+1 ≤ n) :
    Within p n (addr (p+i)) := by
  unfold Fits at h
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega


private theorem cmpImm (p : Program) (s : State) (k : BitVec 12) :
    p.evalInst (check k) s =
      (s.setPState (AddWithCarry64 (get s 9) (~~~(k.zeroExtend 64)) true).2).advancePC := by rfl

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (i n : Nat)
    (next : ∀ t, Ready e a 3 t → get t 0 = addr (a.left+(i+1)) →
      get t 3 = addr (i+1) → get t 4 = addr a.count →
      Runs e m a t (skip m a (i+1) n) (scan e m a (i+1) n))
    (s14 : State) (h14 : Ready e a 14 s14)
    (l : get s14 0 = addr (a.left+i)) (idx : get s14 3 = addr i)
    (cnt : get s14 4 = addr a.count) :
    Runs e m a s14 (skip m a (i+1) n)
      (quiet e 14 :: quiet e 15 :: quiet e 16 :: scan e m a (i+1) n) := by
  let s15 := (put s14 0 (get s14 0 + 1)).advancePC
  have w14 : Fragment e s14 s15 (quiet e 14) :=
    one (s := s14) (i := ⟨14,by decide⟩) ha.1 (h14.mem.symm ▸ ha.2.loaded) h14.running h14.pc rfl rfl
      (incStep e.prog s14 0) (Event.mk.injEq .. |>.mpr ⟨h14.pc,h14.sp,rfl,rfl⟩)
  have h15 : Ready e a 15 s15 := h14.update 0 _ (by decide) (by decide)
  let s16 := (put s15 3 (get s15 3 + 1)).advancePC
  have w15 : Fragment e s15 s16 (quiet e 15) :=
    one (s := s15) (i := ⟨15,by decide⟩) ha.1 (h15.mem.symm ▸ ha.2.loaded) h15.running h15.pc rfl rfl
      (incStep e.prog s15 3) (Event.mk.injEq .. |>.mpr ⟨h15.pc,h15.sp,rfl,rfl⟩)
  have h16 : Ready e a 16 s16 := h15.update 3 _ (by decide) (by decide)
  let s17 := s16.setPC (s16.pc + (-52))
  have w16 : Fragment e s16 s17 (quiet e 16) :=
    one (s := s16) (i := ⟨16,by decide⟩) ha.1 (h16.mem.symm ▸ ha.2.loaded) h16.running h16.pc rfl rfl
      rfl (Event.mk.injEq .. |>.mpr ⟨h16.pc,h16.sp,rfl,rfl⟩)
  obtain ⟨f,walk,post⟩ := next s17 (h16.jump 3 (-52) (by decide))
    (by simp (config := {decide := true}) only [s17,s16,s15,getPc,getNext,getPutOther,getPutSame,l]
        unfold addr; rw [← Nat.add_assoc,BitVec.ofNat_add (a.left+i) 1]; rfl)
    (by simp (config := {decide := true}) only [s17,s16,s15,getPc,getNext,getPutOther,getPutSame,idx]
        exact (BitVec.ofNat_add ..).symm)
    (by simp (config := {decide := true}) only [s17,s16,s15,getPc,getNext,getPutOther,getPutSame,cnt])
  exact ⟨f,w14 _ _ (w15 _ _ (w16 _ _ walk)),post⟩


private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s) (ps : PState) :
    Ready e a (i+1) (s.setPState ps).advancePC :=
  ⟨advancePcAt (s := s.setPState ps) h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem Ready.next {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s) :
    Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (fit : i+n = a.count)
    (s3 : State) (h3 : Ready e a 3 s3)
    (l : get s3 0 = addr (a.left+i)) (idx : get s3 3 = addr i) (cnt : get s3 4 = addr a.count) :
    Runs e m a s3 (skip m a i n) (scan e m a i n) := by
  induction n generalizing i s3 with
  | zero =>
    let ps3 := (AddWithCarry64 (addr i) (~~~(addr a.count)) true).2
    let s4 := (s3.setPState ps3).advancePC
    have x3 : get s3 3 = addr i := by exact idx
    have cmp3 : e.prog.evalInst (regOp .SUBS .xzr (r 3) (r 4)) s3 = s4 := by
      unfold s4 ps3
      rw [cmpStep,x3,cnt]
    have w3 : Fragment e s3 s4 (quiet e 3) :=
      one (s := s3) (i := ⟨3,by decide⟩) ha.1 (h3.mem.symm ▸ ha.2.loaded) h3.running h3.pc rfl rfl cmp3 (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
    have h4 : Ready e a 4 s4 :=
      h3.flags ps3
    have w4 : Fragment e s4
        (if addr i = addr a.count then s4.setPC (s4.pc+52) else s4.advancePC) (quiet e 4) := by
      apply one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc rfl rfl
      · change (if ConditionHolds .EQ ps3 then s4.setPC (s4.pc+52) else s4.advancePC) = _
        unfold ps3
        rw [condEQ]
        simp
      · exact (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
    have eq : addr i = addr a.count := congrArg addr (by omega)
    rw [ite_eq_left eq] at w4
    have bound := countBound he
    obtain ⟨f,walk,post⟩ := finish he ha _ (h4.jump 17 52 (by decide)) i (by omega) idx
    exact ⟨f,w3 _ _ (w4 _ _ walk),post⟩
  | succ n ih =>
    let ps3 := (AddWithCarry64 (addr i) (~~~(addr a.count)) true).2
    let s4 := (s3.setPState ps3).advancePC
    have x3 : get s3 3 = addr i := by exact idx
    have cmp3 : e.prog.evalInst (regOp .SUBS .xzr (r 3) (r 4)) s3 = s4 := by
      unfold s4 ps3
      rw [cmpStep,x3,cnt]
    have w3 : Fragment e s3 s4 (quiet e 3) :=
      one (s := s3) (i := ⟨3,by decide⟩) ha.1 (h3.mem.symm ▸ ha.2.loaded) h3.running h3.pc rfl rfl cmp3 (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
    have h4 : Ready e a 4 s4 :=
      h3.flags ps3
    have w4 : Fragment e s4
        (if addr i = addr a.count then s4.setPC (s4.pc+52) else s4.advancePC) (quiet e 4) := by
      apply one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc rfl rfl
      · change (if ConditionHolds .EQ ps3 then s4.setPC (s4.pc+52) else s4.advancePC) = _
        unfold ps3
        rw [condEQ]
        simp
      · exact (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
    have bound := countBound he
    have ne : addr i ≠ addr a.count := by
      intro e
      have v := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : i < 2^64)] at v
      omega
    rw [ite_eq_right ne] at w4
    let s5 := s4.advancePC
    have h5 : Ready e a 5 s5 :=
      h4.next
    let s6 := (put s5 9 ((m (addr (a.left+i))).zeroExtend 64)).advancePC
    have loc5 : get s5 0 + 0#64 = addr (a.left+i) := by rw [BitVec.add_zero];exact l
    have can5 : s5.mem.canRead (get s5 0) 1 = true := by
      rw [← BitVec.add_zero (get s5 0),loc5,h5.mem]
      exact ha.2.readPerm _ (Or.inl (by exact byteWithin he.leftFit (by omega : i+1 ≤ a.count)))
    have read5 : e.prog.evalInst (octet 9 0) s5 = s6 := by
      unfold s6
      rw [loadOctet _ _ _ _ can5,← BitVec.add_zero (get s5 0),loc5,h5.mem,ha.2.memory]
    have w5 : Fragment e s5 s6 (byteLog e 5 (a.left+i)) :=
      one (s := s5) (i := ⟨5,by decide⟩) ha.1 (h5.mem.symm ▸ ha.2.loaded) h5.running h5.pc rfl rfl
        read5 (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc5,rfl⟩)
    have h6 : Ready e a 6 s6 := h5.update 9 _ (by decide) (by decide)
    have next := ih (i+1) (by omega)
    rw [skip_step,scan]
    simp only [tag_is m a i 32 (by decide),tag_is m a i 9 (by decide),
      tag_is m a i 10 (by decide),tag_is m a i 13 (by decide)]
    let ps6 := (AddWithCarry64 (oct m a i) (~~~(32)) true).2
    let s7 := (s6.setPState ps6).advancePC
    have x6 : get s6 9 = oct m a i := by simp (config := {decide := true}) only [s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]
    have cmp6 : e.prog.evalInst (check 32) s6 = s7 := by
      unfold s7 ps6
      rw [cmpImm,x6];rfl
    have w6 : Fragment e s6 s7 (quiet e 6) :=
      one (s := s6) (i := ⟨6,by decide⟩) ha.1 (h6.mem.symm ▸ ha.2.loaded) h6.running h6.pc rfl rfl cmp6 (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
    have h7 : Ready e a 7 s7 :=
      h6.flags ps6
    have w7 : Fragment e s7
        (if oct m a i = 32 then s7.setPC (s7.pc+28) else s7.advancePC) (quiet e 7) := by
      apply one (s := s7) (i := ⟨7,by decide⟩) ha.1 (h7.mem.symm ▸ ha.2.loaded) h7.running h7.pc rfl rfl
      · change (if ConditionHolds .EQ ps6 then s7.setPC (s7.pc+28) else s7.advancePC) = _
        unfold ps6
        rw [condEQ]
        simp
      · exact (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
    by_cases b32 : oct m a i = 32
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 32 (by decide)).mpr b32];decide
      rw [ite_eq_right nz,ite_eq_left b32]
      rw [ite_eq_left b32] at w7
      obtain ⟨f,walk,post⟩ := advance ha i n next _ (h7.jump 14 28 (by decide))
        (by simp (config := {decide := true}) only [s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]) (by simp (config := {decide := true}) only [s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]) (by simp (config := {decide := true}) only [s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt])
      exact ⟨f,w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (walk))))),post⟩
    rw [ite_eq_right b32]
    rw [ite_eq_right b32] at w7
    let s8 := s7.advancePC
    have h8 : Ready e a 8 s8 :=
      h7.next
    let ps8 := (AddWithCarry64 (oct m a i) (~~~(9)) true).2
    let s9 := (s8.setPState ps8).advancePC
    have x8 : get s8 9 = oct m a i := by simp (config := {decide := true}) only [s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]
    have cmp8 : e.prog.evalInst (check 9) s8 = s9 := by
      unfold s9 ps8
      rw [cmpImm,x8];rfl
    have w8 : Fragment e s8 s9 (quiet e 8) :=
      one (s := s8) (i := ⟨8,by decide⟩) ha.1 (h8.mem.symm ▸ ha.2.loaded) h8.running h8.pc rfl rfl cmp8 (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
    have h9 : Ready e a 9 s9 :=
      h8.flags ps8
    have w9 : Fragment e s9
        (if oct m a i = 9 then s9.setPC (s9.pc+20) else s9.advancePC) (quiet e 9) := by
      apply one (s := s9) (i := ⟨9,by decide⟩) ha.1 (h9.mem.symm ▸ ha.2.loaded) h9.running h9.pc rfl rfl
      · change (if ConditionHolds .EQ ps8 then s9.setPC (s9.pc+20) else s9.advancePC) = _
        unfold ps8
        rw [condEQ]
        simp
      · exact (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
    by_cases b9 : oct m a i = 9
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 9 (by decide)).mpr b9];decide
      rw [ite_eq_right nz,ite_eq_left b9]
      rw [ite_eq_left b9] at w9
      obtain ⟨f,walk,post⟩ := advance ha i n next _ (h9.jump 14 20 (by decide))
        (by simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]) (by simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]) (by simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt])
      exact ⟨f,w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (walk))))))),post⟩
    rw [ite_eq_right b9]
    rw [ite_eq_right b9] at w9
    let s10 := s9.advancePC
    have h10 : Ready e a 10 s10 :=
      h9.next
    let ps10 := (AddWithCarry64 (oct m a i) (~~~(10)) true).2
    let s11 := (s10.setPState ps10).advancePC
    have x10 : get s10 9 = oct m a i := by simp (config := {decide := true}) only [s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]
    have cmp10 : e.prog.evalInst (check 10) s10 = s11 := by
      unfold s11 ps10
      rw [cmpImm,x10];rfl
    have w10 : Fragment e s10 s11 (quiet e 10) :=
      one (s := s10) (i := ⟨10,by decide⟩) ha.1 (h10.mem.symm ▸ ha.2.loaded) h10.running h10.pc rfl rfl cmp10 (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,rfl,rfl⟩)
    have h11 : Ready e a 11 s11 :=
      h10.flags ps10
    have w11 : Fragment e s11
        (if oct m a i = 10 then s11.setPC (s11.pc+12) else s11.advancePC) (quiet e 11) := by
      apply one (s := s11) (i := ⟨11,by decide⟩) ha.1 (h11.mem.symm ▸ ha.2.loaded) h11.running h11.pc rfl rfl
      · change (if ConditionHolds .EQ ps10 then s11.setPC (s11.pc+12) else s11.advancePC) = _
        unfold ps10
        rw [condEQ]
        simp
      · exact (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
    by_cases b10 : oct m a i = 10
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 10 (by decide)).mpr b10];decide
      rw [ite_eq_right nz,ite_eq_left b10]
      rw [ite_eq_left b10] at w11
      obtain ⟨f,walk,post⟩ := advance ha i n next _ (h11.jump 14 12 (by decide))
        (by simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]) (by simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]) (by simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt])
      exact ⟨f,w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (walk))))))))),post⟩
    rw [ite_eq_right b10]
    rw [ite_eq_right b10] at w11
    let s12 := s11.advancePC
    have h12 : Ready e a 12 s12 :=
      h11.next
    let ps12 := (AddWithCarry64 (oct m a i) (~~~(13)) true).2
    let s13 := (s12.setPState ps12).advancePC
    have x12 : get s12 9 = oct m a i := by simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]
    have cmp12 : e.prog.evalInst (check 13) s12 = s13 := by
      unfold s13 ps12
      rw [cmpImm,x12];rfl
    have w12 : Fragment e s12 s13 (quiet e 12) :=
      one (s := s12) (i := ⟨12,by decide⟩) ha.1 (h12.mem.symm ▸ ha.2.loaded) h12.running h12.pc rfl rfl cmp12 (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
    have h13 : Ready e a 13 s13 :=
      h12.flags ps12
    have w13 : Fragment e s13
        (if oct m a i ≠ 13 then s13.setPC (s13.pc+16) else s13.advancePC) (quiet e 13) := by
      apply one (s := s13) (i := ⟨13,by decide⟩) ha.1 (h13.mem.symm ▸ ha.2.loaded) h13.running h13.pc rfl rfl
      · change (if ConditionHolds .NE ps12 then s13.setPC (s13.pc+16) else s13.advancePC) = _
        unfold ps12
        rw [condNE]
        simp
      · exact (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
    by_cases b13 : oct m a i = 13
    · have nz : tag m a i ≠ 0 := by rw [(tag_is m a i 13 (by decide)).mpr b13];decide
      rw [ite_eq_right nz,ite_eq_left b13]
      rw [ite_eq_right (show ¬ oct m a i ≠ 13 from fun h => h b13)] at w13
      let s14 := s13.advancePC
      have h14 : Ready e a 14 s14 :=
        h13.next
      obtain ⟨f,walk,post⟩ := advance ha i n next _ h14
        (by simp (config := {decide := true}) only [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]) (by simp (config := {decide := true}) only [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt]) (by simp (config := {decide := true}) only [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt])
      exact ⟨f,w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (w12 _ _ (w13 _ _ (walk))))))))))),post⟩
    rw [ite_eq_right b13]
    rw [ite_eq_left b13] at w13
    rw [ite_eq_left ((tag_zero m a i).mpr ⟨b32,b9,b10,b13⟩)]
    obtain ⟨f,walk,post⟩ := finish he ha _ (h13.jump 17 16 (by decide)) i (by omega) (by simp (config := {decide := true}) only [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,getPc,getNext,getPS,getPutOther,getPutSame,l,idx,cnt])
    exact ⟨f,w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (w12 _ _ (w13 _ _ (walk))))))))))),post⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s0 := e.state
  have h0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  have q : get s0 1 = addr a.query := ha.2.argRegs 1 (by simp [argsList])
  let s1 := (put s0 3 (addr (u64At m (a.query+0)))).advancePC
  have loc0 : get s0 1 + 0 = addr (a.query+0) := by
    simp (config := {decide := true}) only [q,getNext,getPutOther]
    exact (BitVec.ofNat_add ..).symm
  have can0 : s0.mem.canRead (get s0 1 + 0) 8 = true := by
    rw [loc0,h0.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
      (Or.inr (addr_within_sub he.queryFit (by decide : 0+8 ≤ 16) hj)))
  have read0 : e.prog.evalInst (field 3 1 0) s0 = s1 := by
    unfold s1
    rw [loadField _ _ _ _ _ can0,loc0,h0.mem,uintRead e ha]
  have w0 : Fragment e s0 s1 (readLog e 0 (a.query+0)) :=
    one (s := s0) (i := ⟨0,by decide⟩) ha.1 (h0.mem.symm ▸ ha.2.loaded) h0.running h0.pc rfl rfl
      read0 (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc0,rfl⟩)
  have h1 : Ready e a 1 s1 := h0.update 3 _ (by decide) (by decide)
  let s2 := (put s1 4 (addr (u64At m (a.query+8)))).advancePC
  have loc1 : get s1 1 + 8 = addr (a.query+8) := by
    simp (config := {decide := true}) only [s1,q,getNext,getPutOther]
    exact (BitVec.ofNat_add ..).symm
  have can1 : s1.mem.canRead (get s1 1 + 8) 8 = true := by
    rw [loc1,h1.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _
      (Or.inr (addr_within_sub he.queryFit (by decide : 8+8 ≤ 16) hj)))
  have read1 : e.prog.evalInst (field 4 1 8) s1 = s2 := by
    unfold s2
    rw [loadField _ _ _ _ _ can1,loc1,h1.mem,uintRead e ha]
  have w1 : Fragment e s1 s2 (readLog e 1 (a.query+8)) :=
    one (s := s1) (i := ⟨1,by decide⟩) ha.1 (h1.mem.symm ▸ ha.2.loaded) h1.running h1.pc rfl rfl
      read1 (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc1,rfl⟩)
  have h2 : Ready e a 2 s2 := h1.update 4 _ (by decide) (by decide)
  let s3 := (put s2 0 (get s2 0 + get s2 3)).advancePC
  have w2 : Fragment e s2 s3 (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) ha.1 ha.2.loaded h2.running h2.pc rfl rfl
      (addRegStep e.prog s2 0 0 3) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have h3 : Ready e a 3 s3 := h2.update 0 _ (by decide) (by decide)
  have left : get s0 0 = addr a.left := ha.2.argRegs 0 (by simp [argsList])
  have le := he.ordered
  obtain ⟨f,walk,post⟩ := loop he ha (a.count-a.start) a.start (by omega) s3 h3
    (by simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,getPutSame,left,Nat.add_zero,he.startEq]
        exact (BitVec.ofNat_add ..).symm)
    (by simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutOther,getPutSame,Nat.add_zero,he.startEq])
    (by simp (config := {decide := true}) only [s3,s2,getNext,getPutOther,getPutSame,he.countEq])
  exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ walk)),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+1 ≤ a.count ∧ x = ⟨false,addr (a.left+d),1⟩) ∨
      ∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+1 ≤ a.count ∧ x = ⟨false,addr (a.left+d),1⟩) ∨
      ∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.query+d),8⟩) :
    Safe e a (⟨pcAt e i,e.state.sp,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)


private theorem Safe.query {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 16) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 19).skip 18
  exact tail.add 17 [⟨true,addr a.out,8⟩] (by simp)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by

  have aux (k d : Nat) (fit : d+k ≤ a.count) : Safe e a (scan e m a d k) (14*k+5) := by
    induction k generalizing d with
    | zero => exact ((safeFinish e a).skip 4).skip 3
    | succ k ih =>
      have more := (((ih (d+1) (by omega)).skip 16).skip 15).skip 14
      rw [scan]
      have data : ∀ x ∈ [DataAccess.mk false (addr (a.left+d)) 1],
          x = ⟨true, addr a.out, 8⟩ ∨ (∃ i, i+1 ≤ a.count ∧ x = ⟨false,addr (a.left+i),1⟩) ∨
          ∃ i, i+8 ≤ 16 ∧ x = ⟨false,addr (a.query+i),8⟩ :=
        fun _ hx => Or.inr (Or.inl ⟨d,by omega,List.mem_singleton.mp hx⟩)
      by_cases b0 : tag m a d = 32
      · rw [ite_eq_left b0]
        have h := (((((more.skip 7).skip 6).add 5 _ data).skip 4).skip 3)
        exact ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps (by omega)⟩
      rw [ite_eq_right b0]
      by_cases b1 : tag m a d = 9
      · rw [ite_eq_left b1]
        have h := (((((((more.skip 9).skip 8).skip 7).skip 6).add 5 _ data).skip 4).skip 3)
        exact ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps (by omega)⟩
      rw [ite_eq_right b1]
      by_cases b2 : tag m a d = 10
      · rw [ite_eq_left b2]
        have h := (((((((((more.skip 11).skip 10).skip 9).skip 8).skip 7).skip 6).add 5 _ data).skip 4).skip 3)
        exact ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps (by omega)⟩
      rw [ite_eq_right b2]
      by_cases b3 : tag m a d = 13
      · rw [ite_eq_left b3]
        have h := (((((((((((more.skip 13).skip 12).skip 11).skip 10).skip 9).skip 8).skip 7).skip 6).add 5 _ data).skip 4).skip 3)
        exact ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps (by omega)⟩
      rw [ite_eq_right b3]
      have h := ((((((((((((safeFinish e a).skip 13).skip 12).skip 11).skip 10).skip 9).skip 8).skip 7).skip 6).add 5 _ data).skip 4).skip 3)
      exact ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps (by omega)⟩
  have le := _he.ordered
  have h := (((aux (a.count-a.start) a.start (by omega)).skip 2).query 1 8 (by decide)).query 0 0 (by decide)
  exact ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps (by unfold stepBound;omega)⟩

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · have : j = 0 := by have := List.mem_range.mp hj; change j < 1 at this; omega
    subst j
    exact Or.inl (by simpa [addr] using byteWithin he.leftFit hd)
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,status,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨⟨status,out⟩, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (he₂ : Entry m₂ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have aux (k d : Nat) (fit : d+k ≤ a.count) : scan e₁ m₁ a d k = scan e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp only [scan,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := tagAgree he he₂ hm d (by omega)
      simp only [scan,byteLog,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1,eq,same]
  have le := he.ordered
  have all := aux (a.count-a.start) a.start (by omega)
  simp only [footprint,all,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.AppSpace.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ he₂ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2100000, 0, 0, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 80 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.left)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.out)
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

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first | (intro i hi; change i < 0 at hi; omega) | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 80 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 16) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.AppSpace
