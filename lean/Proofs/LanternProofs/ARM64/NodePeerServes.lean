import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodePeerServes
import LanternModels.ARM64.lantern_node_peer_servesImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodePeerServes

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodePeerServes
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 16

def words : Preset → Array (BitVec 32)
  | .mainnet => lantern_node_peer_serves.words0
  | .minimal => lantern_node_peer_serves.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish : Instr := .str .X64 (r 11) (.Offset (r 2) 0)

private abbrev plusEpoch (p : Preset) := immOp .ADDS 9 9 (BitVec.ofNat 12 (epoch p))

def instrs (p : Preset) : Array Instr :=
  #[movZ 11 0, field 9 0 16, .tbz .W32 false (r 9) 0 44, field 1 1 0,
    field 9 0 112, regOp .SUBS .xzr (r 1) (r 9), .bCond .CC 28,
    field 9 0 104, plusEpoch p, .bCond .CS 12,
    regOp .SUBS .xzr (r 9) (r 1), .bCond .CC 8, movZ 11 1,
    publish, movZ 0 0, retInst]

theorem decoded (p : Preset) (i : Fin 16) :
    decode (words p)[i.val]! = some (instrs p)[i.val]! := by cases p <;> decide +revert

def program (p : Preset) (e : Env) : Program := .ofWords e.base (words p).toList

structure Image (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 64
  prog : e.prog = program p e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image a.preset e ∧ Admissible (argsList a) 0 (contract.readable m a) (contract.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Preset} (h : Image p e) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 16} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs p)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by cases p <;> exact i.isLt⟩]
  have ix : i.val < (words p).size := by cases p <;> exact i.isLt
  simpa only [getElem!_pos (words p) i.val ix] using decoded p i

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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 11))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 2#5)) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} {p : Preset} (h : Image p e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 64 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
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
    {p : Preset} (hi : Image p e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instrs p)[i.val]! = false)
    (noCall : isCall (instrs p)[i.val]! = false)
    (step : e.prog.evalInst (instrs p)[i.val]! s = t)
    (observed : event (instrs p)[i.val]! s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instrs p)[i.val]! s = ev by rw [hi.mkEvent, observed]] at hw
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
  [⟨pcAt e 13,e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e 14, quiet e 15]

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
    (he : Entry m a) (ha : admitted e m a) (b : State) (h : Ready e a 13 b)
    (n : Nat) (bound : n < 2^64) (index : get b 11 = addr n) :
    Runs e m a b n (finishLog e a) := by
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e 14 :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e 15 := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨15,by decide⟩) ha.1 loaded' pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 15 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e 13,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨13,by decide⟩) ha.1 loaded h.running pb rfl rfl store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e 14) :=
    one (s := c) (i := ⟨14,by decide⟩) ha.1 loaded' h.running pc rfl rfl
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

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]


private theorem carry (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x y false).2 = decide (x+y < x) := by
  simp only [ConditionHolds,AddWithCarry64, Bool.false_eq_true,ite_false]
  rw [BitVec.msb_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_zero]
  omega

private theorem addStep (e : Env) (s : State) (p : Preset) :
    e.prog.evalInst (plusEpoch p) s =
      ((put s 9 (get s 9 + addr (epoch p))).setPState
        (AddWithCarry64 (get s 9) (addr (epoch p)) false).2).advancePC := by
  cases p <;> simp [Program.evalInst,plusEpoch,epoch_eq,execInstWithSvc,evalAddSub,State.writeReg,
    State.readReg,addWithCarry64_false_res,addr]

private theorem test (e : Env) (s : State) :
    e.prog.evalInst (.tbz .W32 false (r 9) 0 44) s =
      if get s 9 &&& 1 = 0 then s.setPC (s.pc+44) else s.advancePC := by
  simp only [flag_eq]
  simp [Program.evalInst,execInstWithSvc]

def rd (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [⟨false, addr p, 8⟩], none⟩

def events (e : Env) (a : Args) (route : Path) : List Event :=
  let done := finishLog e a
  let yes := quiet e 12 :: done
  let last := quiet e 10 :: quiet e 11 :: (if route = .late then done else yes)
  let check := rd e 7 (a.peer+104) :: quiet e 8 :: quiet e 9 :: (if route = .wrap then yes else last)
  let start := rd e 3 a.slot :: rd e 4 (a.peer+112) :: quiet e 5 :: quiet e 6 ::
    (if route = .early then done else check)
  quiet e 0 :: rd e 1 (a.peer+16) :: quiet e 2 :: (if route = .absent then done else start)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (path m a)

private theorem yes {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (h : Ready e a 12 s) :
    Runs e m a s 1 (quiet e 12 :: finishLog e a) := by
  let b := (put s 11 1).advancePC
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have step : Fragment e s b (quiet e 12) :=
    one (s := s) (i := ⟨12,by decide⟩) ha.1 loaded h.running h.pc rfl rfl
      (movZStep e.prog s 11 1) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have H : Ready e a 13 b := by
    refine ⟨advancePcAt (s := put s 11 1) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),h.saved j lo up]
  obtain ⟨f,w,post⟩ := finish he ha b H 1 (by decide)
    (by simp (config := {decide := true}) only [b,getNext,getPutSame])
  exact ⟨f,step _ _ w,post⟩

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (ref m a) (footprint e m a) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  let x := flags m a
  let q := slot m a
  let y := earliest m a
  let z := headSlot m a
  let b := addr (epoch a.preset)
  have peerArg : get s0 0 = addr a.peer := h.argRegs 0 (by simp [argsList])
  have slotArg : get s0 1 = addr a.slot := h.argRegs 1 (by simp [argsList])
  have output : get s0 2 = addr a.out := h.argRegs 2 (by simp [argsList])
  let s1 := (put s0 11 0).advancePC
  let s2 := (put s1 9 x).advancePC
  let s3 := s2.advancePC
  let s4 := (put s3 1 q).advancePC
  let s5 := (put s4 9 y).advancePC
  let s6 := (s5.setPState (AddWithCarry64 q (~~~y) true).2).advancePC
  let s7 := s6.advancePC
  let s8 := (put s7 9 z).advancePC
  let s9 := ((put s8 9 (z+b)).setPState (AddWithCarry64 z b false).2).advancePC
  let s10 := s9.advancePC
  let s11 := (s10.setPState (AddWithCarry64 (z+b) (~~~q) true).2).advancePC
  let s12 := s11.advancePC
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have at6 : s6.pc = pcAt e 6 := advancePcAt at5
  have at7 : s7.pc = pcAt e 7 := advancePcAt at6
  have at8 : s8.pc = pcAt e 8 := advancePcAt at7
  have at9 : s9.pc = pcAt e 9 := advancePcAt at8
  have at10 : s10.pc = pcAt e 10 := advancePcAt at9
  have at11 : s11.pc = pcAt e 11 := advancePcAt at10
  have at12 : s12.pc = pcAt e 12 := advancePcAt at11
  have got0 : e.prog.evalInst (instrs a.preset)[0]! s0 = s1 := by
    exact movZStep e.prog s0 11 0
  have f0 : Fragment e s0 (s1) (quiet e 0) :=
    one (s := s0) (i := ⟨0,by decide⟩) hi h.loaded h.running at0 rfl rfl got0
      (Event.mk.injEq .. |>.mpr ⟨at0,rfl,rfl,rfl⟩)
  have in1 : get s1 0 + 16 = addr (a.peer+16) := by
    simp (config := {decide := true}) only [s1,getPS,getNext,getPutOther,peerArg]
    exact (BitVec.ofNat_add ..).symm
  have got1 : e.prog.evalInst (instrs a.preset)[1]! s1 = s2 := by
    have perm : s1.mem.canRead (get s1 0 + 16) 8 = true := by
      rw [in1]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl
        (addr_within_sub he.peerFit (by decide : 16+8 ≤ 240) hj)))
    change e.prog.evalInst (field 9 0 16) s1 = _
    rw [loadField _ _ _ _ _ perm,in1,show s1.mem = e.state.mem from rfl,uintRead e ha]
    <;> rfl
  have f1 : Fragment e s1 (s2) (rd e 1 (a.peer+16)) :=
    one (s := s1) (i := ⟨1,by decide⟩) hi h.loaded h.running at1 rfl rfl got1
      (Event.mk.injEq .. |>.mpr ⟨at1,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in1,rfl⟩)
  have got2 : e.prog.evalInst (instrs a.preset)[2]! s2 = if x &&& 1 = 0 then s2.setPC (s2.pc+44) else s3 := by
    change e.prog.evalInst (.tbz .W32 false (r 9) 0 44) s2 = _
    rw [test]
    simp (config := {decide := true}) only [s3,s2,getNext,getPutSame]
  have f2 : Fragment e s2 (if x &&& 1 = 0 then s2.setPC (s2.pc+44) else s3) (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) hi h.loaded h.running at2 rfl rfl got2
      (Event.mk.injEq .. |>.mpr ⟨at2,rfl,rfl,rfl⟩)
  have in3 : get s3 1 + 0 = addr (a.slot) := by
    simp (config := {decide := true}) only [s3,s2,s1,getPS,getNext,getPutOther,slotArg]
    exact BitVec.add_zero _
  have got3 : e.prog.evalInst (instrs a.preset)[3]! s3 = s4 := by
    have perm : s3.mem.canRead (get s3 1 + 0) 8 = true := by
      rw [in3]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr
        (addr_within_sub he.slotFit (by decide : 0+8 ≤ 8) hj)))
    change e.prog.evalInst (field 1 1 0) s3 = _
    rw [loadField _ _ _ _ _ perm,in3,show s3.mem = e.state.mem from rfl,uintRead e ha]
    <;> rfl
  have f3 : Fragment e s3 (s4) (rd e 3 (a.slot)) :=
    one (s := s3) (i := ⟨3,by decide⟩) hi h.loaded h.running at3 rfl rfl got3
      (Event.mk.injEq .. |>.mpr ⟨at3,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in3,rfl⟩)
  have in4 : get s4 0 + 112 = addr (a.peer+112) := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getPS,getNext,getPutOther,peerArg]
    exact (BitVec.ofNat_add ..).symm
  have got4 : e.prog.evalInst (instrs a.preset)[4]! s4 = s5 := by
    have perm : s4.mem.canRead (get s4 0 + 112) 8 = true := by
      rw [in4]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl
        (addr_within_sub he.peerFit (by decide : 112+8 ≤ 240) hj)))
    change e.prog.evalInst (field 9 0 112) s4 = _
    rw [loadField _ _ _ _ _ perm,in4,show s4.mem = e.state.mem from rfl,uintRead e ha]
    <;> rfl
  have f4 : Fragment e s4 (s5) (rd e 4 (a.peer+112)) :=
    one (s := s4) (i := ⟨4,by decide⟩) hi h.loaded h.running at4 rfl rfl got4
      (Event.mk.injEq .. |>.mpr ⟨at4,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in4,rfl⟩)
  have got5 : e.prog.evalInst (instrs a.preset)[5]! s5 = s6 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 1) (r 9)) s5 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getPS,getNext,getPutSame,getPutOther]
  have f5 : Fragment e s5 (s6) (quiet e 5) :=
    one (s := s5) (i := ⟨5,by decide⟩) hi h.loaded h.running at5 rfl rfl got5
      (Event.mk.injEq .. |>.mpr ⟨at5,rfl,rfl,rfl⟩)
  have got6 : e.prog.evalInst (instrs a.preset)[6]! s6 = if q < y then s6.setPC (s6.pc+28) else s7 := by
    change (if ConditionHolds .CC (AddWithCarry64 q (~~~y) true).2 then _ else _) = _
    simp only [condCC,decide_eq_true_eq] <;> rfl
  have f6 : Fragment e s6 (if q < y then s6.setPC (s6.pc+28) else s7) (quiet e 6) :=
    one (s := s6) (i := ⟨6,by decide⟩) hi h.loaded h.running at6 rfl rfl got6
      (Event.mk.injEq .. |>.mpr ⟨at6,rfl,rfl,rfl⟩)
  have in7 : get s7 0 + 104 = addr (a.peer+104) := by
    simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,getPS,getNext,getPutOther,peerArg]
    exact (BitVec.ofNat_add ..).symm
  have got7 : e.prog.evalInst (instrs a.preset)[7]! s7 = s8 := by
    have perm : s7.mem.canRead (get s7 0 + 104) 8 = true := by
      rw [in7]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl
        (addr_within_sub he.peerFit (by decide : 104+8 ≤ 240) hj)))
    change e.prog.evalInst (field 9 0 104) s7 = _
    rw [loadField _ _ _ _ _ perm,in7,show s7.mem = e.state.mem from rfl,uintRead e ha]
    <;> rfl
  have f7 : Fragment e s7 (s8) (rd e 7 (a.peer+104)) :=
    one (s := s7) (i := ⟨7,by decide⟩) hi h.loaded h.running at7 rfl rfl got7
      (Event.mk.injEq .. |>.mpr ⟨at7,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in7,rfl⟩)
  have got8 : e.prog.evalInst (instrs a.preset)[8]! s8 = s9 := by
    change e.prog.evalInst (plusEpoch a.preset) s8 = _
    rw [addStep]
    simp (config := {decide := true}) only [s9,s8,b,getNext,getPutSame]
  have f8 : Fragment e s8 (s9) (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) hi h.loaded h.running at8 rfl rfl got8
      (Event.mk.injEq .. |>.mpr ⟨at8,rfl,rfl,rfl⟩)
  have got9 : e.prog.evalInst (instrs a.preset)[9]! s9 = if z+b < z then s9.setPC (s9.pc+12) else s10 := by
    change (if ConditionHolds .CS (AddWithCarry64 z b false).2 then _ else _) = _
    simp only [carry,decide_eq_true_eq] <;> rfl
  have f9 : Fragment e s9 (if z+b < z then s9.setPC (s9.pc+12) else s10) (quiet e 9) :=
    one (s := s9) (i := ⟨9,by decide⟩) hi h.loaded h.running at9 rfl rfl got9
      (Event.mk.injEq .. |>.mpr ⟨at9,rfl,rfl,rfl⟩)
  have got10 : e.prog.evalInst (instrs a.preset)[10]! s10 = s11 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 1)) s10 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPS,getNext,getPutSame,getPutOther]
  have f10 : Fragment e s10 (s11) (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) hi h.loaded h.running at10 rfl rfl got10
      (Event.mk.injEq .. |>.mpr ⟨at10,rfl,rfl,rfl⟩)
  have got11 : e.prog.evalInst (instrs a.preset)[11]! s11 = if z+b < q then s11.setPC (s11.pc+8) else s12 := by
    change (if ConditionHolds .CC (AddWithCarry64 (z+b) (~~~q) true).2 then _ else _) = _
    simp only [condCC,decide_eq_true_eq] <;> rfl
  have f11 : Fragment e s11 (if z+b < q then s11.setPC (s11.pc+8) else s12) (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) hi h.loaded h.running at11 rfl rfl got11
      (Event.mk.injEq .. |>.mpr ⟨at11,rfl,rfl,rfl⟩)
  rw [ref_eq,footprint,path,pathOf]
  by_cases c2 : x &&& 1 = 0
  · rw [ite_eq_left c2] at f2 ⊢
    have H : Ready e a 13 (s2.setPC (s2.pc+44)) := by
      refine ⟨pcForward at2 44 (by decide),h.running,rfl,rfl,rfl,?_,?_⟩
      · simp (config := {decide := true}) only [s2,s1,getPc,getNext,getPS,getPutOther,output]
      · intro j lo up
        simp only [s0,s2,s1,getPc,getNext,getPS,
          getPutOther _ _ _ _ (apartReg lo up (by decide : 1 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18))]
    obtain ⟨final,w,post⟩ := finish he ha _ H 0 (by decide)
      (by simp (config := {decide := true}) only [s2,s1,getPc,getNext,getPS,getPutOther,getPutSame])
    exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ w))),post⟩
  rw [ite_eq_right c2] at f2 ⊢
  by_cases c6 : q < y
  · rw [ite_eq_left c6] at f6 ⊢
    have H : Ready e a 13 (s6.setPC (s6.pc+28)) := by
      refine ⟨pcForward at6 28 (by decide),h.running,rfl,rfl,rfl,?_,?_⟩
      · simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,getPutOther,output]
      · intro j lo up
        simp only [s0,s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,
          getPutOther _ _ _ _ (apartReg lo up (by decide : 1 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18))]
    obtain ⟨final,w,post⟩ := finish he ha _ H 0 (by decide)
      (by simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,getPutOther,getPutSame])
    exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ w))))))),post⟩
  rw [ite_eq_right c6] at f6 ⊢
  by_cases c9 : z+b < z
  · rw [ite_eq_left c9] at f9 ⊢
    have H : Ready e a 12 (s9.setPC (s9.pc+12)) := by
      refine ⟨pcForward at9 12 (by decide),h.running,rfl,rfl,rfl,?_,?_⟩
      · simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,getPutOther,output]
      · intro j lo up
        simp only [s0,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,
          getPutOther _ _ _ _ (apartReg lo up (by decide : 1 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18))]
    obtain ⟨final,w,post⟩ := yes he ha _ H
    exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ w)))))))))),post⟩
  rw [ite_eq_right c9] at f9 ⊢
  by_cases c11 : z+b < q
  · rw [ite_eq_left c11] at f11 ⊢
    have H : Ready e a 13 (s11.setPC (s11.pc+8)) := by
      refine ⟨pcForward at11 8 (by decide),h.running,rfl,rfl,rfl,?_,?_⟩
      · simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,getPutOther,output]
      · intro j lo up
        simp only [s0,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,
          getPutOther _ _ _ _ (apartReg lo up (by decide : 1 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18))]
    obtain ⟨final,w,post⟩ := finish he ha _ H 0 (by decide)
      (by simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,getPutOther,getPutSame])
    exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ (f11 _ _ w)))))))))))),post⟩
  rw [ite_eq_right c11] at f11 ⊢
  have H : Ready e a 12 s12 := by
    refine ⟨at12,h.running,rfl,rfl,rfl,?_,?_⟩
    · simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,getPutOther,output]
    · intro j lo up
      simp only [s0,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getNext,getPS,
        getPutOther _ _ _ _ (apartReg lo up (by decide : 1 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18))]
  obtain ⟨final,w,post⟩ := yes he ha _ H
  exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ (f11 _ _ w)))))))))))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses, x = ⟨true,addr a.out,8⟩ ∨
    x = ⟨false,addr (a.peer+16),8⟩ ∨ x = ⟨false,addr a.slot,8⟩ ∨
    x = ⟨false,addr (a.peer+112),8⟩ ∨ x = ⟨false,addr (a.peer+104),8⟩
  steps : l.length ≤ fuel

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_ : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  unfold footprint
  cases path m a <;> refine ⟨?_,rfl,?_,by simp [stepBound,events,finishLog]⟩
  all_goals
    intro x hx
    simp [events,finishLog,rd,quiet] at hx
    repeat' first | (solve | simp) | (subst x; simp [rd,quiet]) | rcases hx with rfl|hx

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl|rfl|rfl|rfl|rfl
  · exact addr_within_sub he.outFits (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.peerFit (by decide : 16+8 ≤ 240) (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.slotFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj))
  · exact Or.inl (addr_within_sub he.peerFit (by decide : 112+8 ≤ 240) (List.mem_range.mp hj))
  · exact Or.inl (addr_within_sub he.peerFit (by decide : 104+8 ≤ 240) (List.mem_range.mp hj))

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
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  unfold footprint
  rw [samePath he hm]
  cases path m₂ a <;> simp only [events,rd,quiet,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodePeerServes.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .mainnet).toList
private def sampleData (_q : Lantern.Reference.Address) : BitVec 8 :=
  0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 64 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.peer)).write 1 (addr sampleArgs.slot)).write 2 (addr sampleArgs.out)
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
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]; exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 64 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 64 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 240) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NodePeerServes
