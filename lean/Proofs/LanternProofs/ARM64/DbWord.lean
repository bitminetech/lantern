import LanternProofs.ARM64.lantern_node_size.Steps
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.DbWord
import LanternModels.ARM64.lantern_db_wordImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.DbWord

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbWord
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 275000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 7*a.bytes+11

abbrev words := lantern_db_word.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private abbrev octet (dst base : Nat) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r base) 0)
private def publish : Instr := .str .X64 (r 9) (.Offset (r 2) 0)

private abbrev cmpEight : Instr := .addSubImm .W64 .SUBS .xzr (r 10) 8 false

def instrs : Array Instr :=
  #[movZ 9 0, field 10 1 0#64, cmpEight, .bCond .CC 16, lsr 11 10 63,
    .cbz .W64 true (r 11) 36, movZ 10 8, .cbz .W64 false (r 10) 28,
    immOp .SUB 10 10 1, regOp .ADD (r 11) (r 0) (r 10), octet 11 11, lsl 9 9 8,
    regOp .ADD (r 9) (r 9) (r 11), .b (-24), publish, movZ 0 0, retInst]

theorem decoded (i : Fin 17) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 68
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 17} (pc : s.pc = pcAt e i.val) :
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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 9))).advancePC := by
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
  have hsize : e.prog.code.length = 68 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 68 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 17}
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
  [⟨pcAt e 14,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 15, quiet e 16]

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
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 14 b)
    (n : Nat) (bound : n < 2^64) (index : get b 9 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 15 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 16 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨16,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 16 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 14,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨14,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 15) :=
    one (s := c) (i := ⟨15,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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

private theorem decStep (p : Program) (s : State) :
    p.evalInst (immOp .SUB 10 10 1) s = (put s 10 (get s 10 - 1)).advancePC := by
  change (put s 10 (AddWithCarry64 (get s 10) (~~~1) true).1).advancePC = _
  rw [subResult]

private theorem byteWithin {p n i : Nat} (h : Fits p n) (hi : i+1 ≤ n) :
    Within p n (addr (p+i)) := by
  unfold Fits at h
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def byteLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,1⟩],none⟩

def scan (e : Env) (a : Args) : Nat → List Event
  | 0 => quiet e 7 :: finishLog e a
  | i+1 => quiet e 7 :: quiet e 8 :: quiet e 9 :: byteLog e 10 (a.table+i) ::
    quiet e 11 :: quiet e 12 :: quiet e 13 :: scan e a i

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 a.query :: quiet e 2 :: quiet e 3 ::
    if a.count < 8 then scan e a a.bytes else
      quiet e 4 :: quiet e 5 ::
        if a.count < 2^63 then quiet e 6 :: scan e a a.bytes else finishLog e a

private theorem extend {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
    {n : Nat} {ev : Event} {log : List Event}
    (step : Fragment e s t ev) (rest : Runs e m a t n log) : Runs e m a s n (ev :: log) := by
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,step _ _ walk,post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i : Nat) (hi : i ≤ a.bytes)
    (s7 : State) (h7 : Ready e a 7 s7)
    (base : get s7 0 = addr a.table) (acc : get s7 9 = addr (suffix m a i))
    (ix : get s7 10 = addr i) : Runs e m a s7 (ref m a) (scan e a i) := by
  induction i generalizing s7 with
  | zero =>
    have br : e.prog.evalInst (.cbz .W64 false (r 10) 28) s7 = s7.setPC (s7.pc+28) := by
      rw [conditionZero,ite_eq_left (show get s7 10 = 0 from ix)]
    have last := finish he ha _ (h7.jump 14 28 rfl) _ (ref_bound he)
      (by rw [getPc,acc,suffix_start he])
    exact extend (one (s := s7) (i := ⟨7,by decide⟩) ha.1 (h7.mem.symm ▸ ha.2.loaded)
      h7.running h7.pc rfl rfl br (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)) last
  | succ i ih =>
    have nz : get s7 10 ≠ 0 := by
      have := bytes_le a
      rw [ix,Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i+1 < 2^64)]
      change i+1 ≠ 0
      omega
    let s8 := s7.advancePC
    have h8 : Ready e a 8 s8 := ⟨advancePcAt (s := s7) h7.pc,h7.running,h7.mem,h7.sp,h7.fp,h7.out,h7.saved⟩
    have w7 : Fragment e s7 s8 (quiet e 7) :=
      one (s := s7) (i := ⟨7,by decide⟩) ha.1 (h7.mem.symm ▸ ha.2.loaded) h7.running h7.pc rfl rfl
        (by change e.prog.evalInst (.cbz .W64 false (r 10) 28) s7 = _; rw [conditionZero,ite_eq_right nz]) (Event.mk.injEq .. |>.mpr ⟨h7.pc,h7.sp,rfl,rfl⟩)
    let s9 := (put s8 10 (addr i)).advancePC
    have w8 : Fragment e s8 s9 (quiet e 8) :=
      one (s := s8) (i := ⟨8,by decide⟩) ha.1 (h8.mem.symm ▸ ha.2.loaded) h8.running h8.pc rfl rfl
        (by change e.prog.evalInst (immOp .SUB 10 10 1) s8 = _; rw [decStep,show get s8 10 = addr (i+1) from ix];unfold addr;rw [BitVec.ofNat_add,show (1#64) = (1 : BitVec 64) from rfl,BitVec.add_sub_cancel]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
    have h9 : Ready e a 9 s9 := h8.update 10 _ (by decide) (by decide)
    have base9 : get s9 0 = addr a.table := by
      simp (config := {decide := true}) only [s9,s8,getNext,getPutOther,base]
    have ix9 : get s9 10 = addr i := by simp (config := {decide := true}) only [s9,getNext,getPutSame]
    let s10 := (put s9 11 (addr (a.table+i))).advancePC
    have w9 : Fragment e s9 s10 (quiet e 9) :=
      one (s := s9) (i := ⟨9,by decide⟩) ha.1 (h9.mem.symm ▸ ha.2.loaded) h9.running h9.pc rfl rfl
        (by change e.prog.evalInst (regOp .ADD (r 11) (r 0) (r 10)) s9 = _; rw [addRegStep,base9,ix9,← BitVec.ofNat_add]) (Event.mk.injEq .. |>.mpr ⟨h9.pc,h9.sp,rfl,rfl⟩)
    have h10 : Ready e a 10 s10 := h9.update 11 _ (by decide) (by decide)
    let s11 := (put s10 11 ((m (addr (a.table+i))).zeroExtend 64)).advancePC
    have loc : get s10 11 + 0#64 = addr (a.table+i) := by
      simp (config := {decide := true}) only [s10,BitVec.add_zero,getNext,getPutSame]
    have can : s10.mem.canRead (get s10 11) 1 = true := by
      rw [← BitVec.add_zero (get s10 11),loc,h10.mem]
      exact ha.2.readPerm _ (Or.inl (byteWithin he.tableFit hi))
    have read : e.prog.evalInst (octet 11 11) s10 = s11 := by
      unfold s11
      rw [loadOctet _ _ _ _ can,← BitVec.add_zero (get s10 11),loc,h10.mem,ha.2.memory]
    have w10 : Fragment e s10 s11 (byteLog e 10 (a.table+i)) :=
      one (s := s10) (i := ⟨10,by decide⟩) ha.1 (h10.mem.symm ▸ ha.2.loaded) h10.running h10.pc rfl rfl
        read (Event.mk.injEq .. |>.mpr ⟨h10.pc,h10.sp,congrArg (fun p => [DataAccess.mk false p 1]) loc,rfl⟩)
    have h11 : Ready e a 11 s11 := h10.update 11 _ (by decide) (by decide)
    let s12 := (put s11 9 (get s11 9 <<< 8)).advancePC
    have w11 : Fragment e s11 s12 (quiet e 11) :=
      one (s := s11) (i := ⟨11,by decide⟩) ha.1 (h11.mem.symm ▸ ha.2.loaded) h11.running h11.pc rfl rfl
        (lslStep e.prog s11 9 9 8 (by decide) (by decide)) (Event.mk.injEq .. |>.mpr ⟨h11.pc,h11.sp,rfl,rfl⟩)
    have h12 : Ready e a 12 s12 := h11.update 9 _ (by decide) (by decide)
    let s13 := (put s12 9 (get s12 9 + get s12 11)).advancePC
    have w12 : Fragment e s12 s13 (quiet e 12) :=
      one (s := s12) (i := ⟨12,by decide⟩) ha.1 (h12.mem.symm ▸ ha.2.loaded) h12.running h12.pc rfl rfl
        (addRegStep e.prog s12 9 9 11) (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
    have h13 : Ready e a 13 s13 := h12.update 9 _ (by decide) (by decide)
    have w13 : Fragment e s13 (s13.setPC (s13.pc+(-24))) (quiet e 13) :=
      one (s := s13) (i := ⟨13,by decide⟩) ha.1 (h13.mem.symm ▸ ha.2.loaded) h13.running h13.pc rfl rfl
        (rfl) (Event.mk.injEq .. |>.mpr ⟨h13.pc,h13.sp,rfl,rfl⟩)
    have rest := ih (by omega) _ (h13.jump 7 (-24) rfl)
      (by simp (config := {decide := true}) only [s13,s12,s11,s10,getPc,getNext,getPutOther,base9])
      (by simp (config := {decide := true}) only [s13,s12,s11,s10,s9,s8,getPc,getNext,getPutOther,getPutSame,acc]
          exact suffix_step hi)
      (by simp (config := {decide := true}) only [s13,s12,s11,s10,getPc,getNext,getPutOther,ix9])
    exact extend w7 (extend w8 (extend w9 (extend w10 (extend w11 (extend w12 (extend w13 rest))))))

private theorem branchSign (s : State) (p : Program) (n : Nat)
    (top : (get s 11 = 0) ↔ n < 2^63) :
    p.evalInst (.cbz .W64 true (r 11) 36) s =
      if n < 2^63 then s.advancePC else s.setPC (s.pc+36) := by
  change s.readReg64 (r 11) = 0 ↔ _ at top
  simp [Program.evalInst,execInstWithSvc,State.readReg]
  <;> simp only [show (0#64) = (0 : BitVec 64) from rfl,top,ite_not]

private theorem compareStep (p : Program) (s : State) :
    p.evalInst cmpEight s = (s.setPState (AddWithCarry64 (get s 10) (~~~8#64) true).2).advancePC := by
  rfl

private theorem large {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (short : ¬a.count < 8)
    (s4 : State) (h4 : Ready e a 4 s4) (base : get s4 0 = addr a.table)
    (acc : get s4 9 = addr (suffix m a a.bytes)) (raw : get s4 10 = addr a.count) :
    Runs e m a s4 (ref m a) (quiet e 4 :: quiet e 5 ::
        if a.count < 2^63 then quiet e 6 :: scan e a a.bytes else finishLog e a) := by
  let s5 := (put s4 11 (get s4 10 >>> 63)).advancePC
  have w4 : Fragment e s4 s5 (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 (h4.mem.symm ▸ ha.2.loaded) h4.running h4.pc rfl rfl
      (lsrStep e.prog s4 11 10 63 (by decide)) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have h5 : Ready e a 5 s5 := h4.update 11 _ (by decide) (by decide)
  have top : (get s5 11 = 0) ↔ a.count < 2^63 := by
    have value : get s5 11 = get s4 10 >>> 63 := by unfold s5;rw [getNext,getPutSame _ 11 _ (by decide)]
    have orig : get s4 10 = addr a.count := raw
    rw [value,orig]
    exact topBit (countBound he)
  have sign : e.prog.evalInst (.cbz .W64 true (r 11) 36) s5 =
      if a.count < 2^63 then s5.advancePC else s5.setPC (s5.pc+36) := by
    exact branchSign s5 e.prog a.count top
  have w5 : Fragment e s5 (if a.count < 2^63 then s5.advancePC else s5.setPC (s5.pc+36)) (quiet e 5) :=
    one (s := s5) (i := ⟨5,by decide⟩) ha.1 (h5.mem.symm ▸ ha.2.loaded) h5.running h5.pc rfl rfl
      (sign) (Event.mk.injEq .. |>.mpr ⟨h5.pc,h5.sp,rfl,rfl⟩)
  have kept : get s5 9 = addr (suffix m a a.bytes) := by
    simp (config := {decide := true}) only [s5,getNext,getPutOther,acc]
  apply extend w4
  by_cases pos : a.count < 2^63
  · rw [ite_eq_left pos] at w5 ⊢
    let s6 := s5.advancePC
    have h6 : Ready e a 6 s6 :=
      ⟨advancePcAt (s := s5) h5.pc,h5.running,h5.mem,h5.sp,h5.fp,h5.out,h5.saved⟩
    let s7 := (put s6 10 (addr 8)).advancePC
    have w6 : Fragment e s6 s7 (quiet e 6) :=
      one (s := s6) (i := ⟨6,by decide⟩) ha.1 (h6.mem.symm ▸ ha.2.loaded) h6.running h6.pc rfl rfl
        (movZStep e.prog s6 10 8) (Event.mk.injEq .. |>.mpr ⟨h6.pc,h6.sp,rfl,rfl⟩)
    have h7 : Ready e a 7 s7 := h6.update 10 _ (by decide) (by decide)
    exact extend w5 (extend w6 (loop he ha _ (Nat.le_refl _) _ h7
      (by simp (config := {decide := true}) only [s7,s6,s5,getNext,getPutOther,base])
      (by simp (config := {decide := true}) only [s7,s6,getNext,getPutOther,kept])
      (by simp (config := {decide := true}) only [s7,getNext,getPutSame,full short pos])))
  · rw [ite_eq_right pos] at w5 ⊢
    rw [negative pos,suffix_start he] at kept
    exact extend w5 (finish he ha _ (h5.jump 14 36 rfl) _ (ref_bound he) kept)

private theorem classify {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s2 : State) (h2 : Ready e a 2 s2)
    (base : get s2 0 = addr a.table) (acc : get s2 9 = addr (suffix m a a.bytes))
    (raw : get s2 10 = addr a.count) :
    Runs e m a s2 (ref m a) (quiet e 2 :: quiet e 3 ::
      if a.count < 8 then scan e a a.bytes else quiet e 4 :: quiet e 5 ::
        if a.count < 2^63 then quiet e 6 :: scan e a a.bytes else finishLog e a) := by
  let s3 := (s2.setPState (AddWithCarry64 (get s2 10) (~~~8#64) true).2).advancePC
  have h3 : Ready e a 3 s3 :=
    ⟨advancePcAt (s := s2.setPState _) h2.pc,h2.running,h2.mem,h2.sp,h2.fp,h2.out,h2.saved⟩
  have w2 : Fragment e s2 s3 (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) ha.1 (h2.mem.symm ▸ ha.2.loaded) h2.running h2.pc rfl rfl
      (compareStep e.prog s2) (Event.mk.injEq .. |>.mpr ⟨h2.pc,h2.sp,rfl,rfl⟩)
  have cmp : (s3.pstate.c = false) ↔ a.count < 8 := by
    change (AddWithCarry64 (get s2 10) (~~~8#64) true).2.c = false ↔ _
    rw [subC,raw,decide_eq_false_iff_not,show (addr a.count).toNat = a.count % 2^64 from rfl,Nat.mod_eq_of_lt (countBound he)]
    change ¬8 ≤ a.count ↔ a.count < 8
    omega
  have br : e.prog.evalInst (.bCond .CC 16) s3 =
      if a.count < 8 then s3.setPC (s3.pc+16) else s3.advancePC := by
    rw [conditionLo];simp only [cmp]
  have w3 : Fragment e s3 (if a.count < 8 then s3.setPC (s3.pc+16) else s3.advancePC) (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 (h3.mem.symm ▸ ha.2.loaded) h3.running h3.pc rfl rfl
      (br) (Event.mk.injEq .. |>.mpr ⟨h3.pc,h3.sp,rfl,rfl⟩)
  apply extend w2
  by_cases short : a.count < 8
  · rw [ite_eq_left short] at w3 ⊢
    exact extend w3 (loop he ha _ (Nat.le_refl _) _ (h3.jump 7 16 rfl) base acc (by rw [small short];exact raw))
  rw [ite_eq_right short] at w3 ⊢
  apply extend w3
  let s4 := s3.advancePC
  have h4 : Ready e a 4 s4 :=
    ⟨advancePcAt (s := s3) h3.pc,h3.running,h3.mem,h3.sp,h3.fp,h3.out,h3.saved⟩
  exact large he ha short s4 h4 base acc raw

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s0 := e.state
  have h0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,rfl,rfl,rfl,
      ha.2.argRegs 2 (by simp [argsList]),fun _ _ _ => rfl⟩
  let s1 := (put s0 9 (0)).advancePC
  have w0 : Fragment e s0 s1 (quiet e 0) :=
    one (s := s0) (i := ⟨0,by decide⟩) ha.1 (h0.mem.symm ▸ ha.2.loaded) h0.running h0.pc rfl rfl
      (movZStep e.prog s0 9 0) (Event.mk.injEq .. |>.mpr ⟨h0.pc,h0.sp,rfl,rfl⟩)
  have h1 : Ready e a 1 s1 := h0.update 9 _ (by decide) (by decide)
  let s2 := (put s1 10 (addr a.count)).advancePC
  have loc : get s1 1 + 0#64 = addr a.query := by
    simp (config := {decide := true}) only [s1,BitVec.add_zero,getNext,getPutOther]
    exact ha.2.argRegs 1 (by simp [argsList])
  have can : s1.mem.canRead (get s1 1 + 0#64) 8 = true := by
    rw [loc,h1.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (Or.inr
      (addr_within_sub he.queryFit (by decide : 0+8 ≤ 8) hj)))
  have read : e.prog.evalInst (field 10 1 0#64) s1 = s2 := by
    unfold s2
    rw [loadField _ _ _ _ _ can,loc,h1.mem,uintRead e ha,he.countEq]
  have w1 : Fragment e s1 s2 (readLog e 1 a.query) :=
    one (s := s1) (i := ⟨1,by decide⟩) ha.1 (h1.mem.symm ▸ ha.2.loaded) h1.running h1.pc rfl rfl
      read (Event.mk.injEq .. |>.mpr ⟨h1.pc,h1.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩)
  have h2 : Ready e a 2 s2 := h1.update 10 _ (by decide) (by decide)
  have base : get s2 0 = addr a.table := by
    simp (config := {decide := true}) only [s2,s1,getNext,getPS,getPutOther]
    exact ha.2.argRegs 0 (by simp [argsList])
  have acc : get s2 9 = addr (suffix m a a.bytes) := by
    simp (config := {decide := true}) only [s2,s1,getNext,getPS,getPutOther,getPutSame,suffix_end]
  have raw : get s2 10 = addr a.count := by simp (config := {decide := true}) only [s2,getNext,getPutSame]
  exact extend w0 (extend w1 (classify he ha s2 h2 base acc raw))

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+1 ≤ a.bytes ∧ x = ⟨false,addr (a.table+d),1⟩) ∨
      ∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+1 ≤ a.bytes ∧ x = ⟨false,addr (a.table+d),1⟩) ∨
      ∃ d, d+8 ≤ 8 ∧ x = ⟨false,addr (a.query+d),8⟩) :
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
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 8) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+1 ≤ a.bytes) :
    Safe e a (byteLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 16).skip 15
  exact tail.add 14 [⟨true,addr a.out,8⟩] (by simp)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have aux (i : Nat) (hi : i ≤ a.bytes) : Safe e a (scan e a i) (7*i+4) := by
    induction i with
    | zero => exact (safeFinish e a).skip 7
    | succ i ih =>
      rw [scan,show 7*(i+1)+4 = 7*i+4+7 by omega]
      exact (((((((ih (by omega)).skip 13).skip 12).skip 11).row 10 i hi).skip 9).skip 8).skip 7
  have done := aux a.bytes (Nat.le_refl _)
  unfold footprint
  split
  · have h := ((((done.skip 3).skip 2).query 1 0 (by decide)).skip 0)
    exact ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps (by unfold stepBound;omega)⟩
  · split
    · exact (((((((done.skip 6).skip 5).skip 4).skip 3).skip 2).query 1 0 (by decide)).skip 0)
    · have h := (((((((safeFinish e a).skip 5).skip 4).skip 3).skip 2).query 1 0 (by decide)).skip 0)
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
    exact Or.inl (by simpa [addr] using byteWithin he.tableFit hd)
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
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have aux (i : Nat) : scan e₁ a i = scan e₂ a i := by
    induction i with
    | zero => simp only [scan,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ i ih => simp only [scan,quiet,byteLog,pcAt,hp.1,hp.2.2.2.2.2.1,ih]
  simp only [footprint,finishLog,readLog,quiet,pcAt,aux,hp.1,hp.2.2.2.2.2.1]

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]

  have same := sameLog he₁ hp hm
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

abbrev ControlTrace := Lantern.Reference.DbWord.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2100000, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 68 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 68
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 68 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 68),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 68 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 68 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 68))]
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
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 68 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 0) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.DbWord
