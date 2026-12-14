import LanternReference.GetMaxPayloadGasLimit
import LanternReference.VerifyAttestationPayloadStatus
import LanternModels.ARM64.lantern_verify_attestation_payload_statusImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.VerifyAttestationPayloadStatus

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyAttestationPayloadStatus
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 19

def words (_ : Preset) := lantern_verify_attestation_payload_status.words0

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish : Instr := .str .X64 (r 3) (.Offset (r 2) 0)

def instrs (_ : Preset) : Array Instr :=
  #[field 3 1 8, .cbz .W64 false (r 3) 56, field 4 0 64, field 5 1 0,
    regOp .SUBS .xzr (r 4) (r 5), .bCond .EQ 72,
    .addSubImm .W64 .SUBS .xzr (r 3) 1 false, .bCond .NE 32,
    field 4 0 272, .cbz .W64 false (r 4) 40, field 4 0 208,
    .addSubImm .W64 .SUBS .xzr (r 4) 2 false, .bCond .EQ 28,
    .addSubImm .W64 .SUBS .xzr (r 4) 1 false, .bCond .EQ 36,
    movZ 3 0, publish, movZ 0 0, retInst,
    movZ 3 44, publish, movZ 0 0, retInst,
    movZ 3 45, publish, movZ 0 0, retInst]

theorem decoded (p : Preset) (i : Fin 27) :
    decode (words p)[i.val]! = some (instrs p)[i.val]! := by cases p <;> decide +revert

def program (p : Preset) (e : Env) : Program := .ofWords e.base (words p).toList

structure Image (p : Preset) (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 108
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 27} (pc : s.pc = pcAt e i.val) :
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
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 2) (get s 3))).advancePC := by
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
  have hsize : e.prog.code.length = 108 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 108 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 27}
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


def finishLog (e : Env) (a : Args) (i : Nat) : List Event :=
  [quiet e i, ⟨pcAt e (i+1),e.state.sp,[⟨true,addr a.out,8⟩],none⟩, quiet e (i+2), quiet e (i+3)]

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

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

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

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  rw [← condEQ]
  rfl
private theorem Ready.next {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s) :
    Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (ps : PState) : Ready e a (i+1) (s.setPState ps).advancePC :=
  ⟨advancePcAt (s := s.setPState ps) h.pc,h.running,h.mem,h.sp,h.fp,h.out,h.saved⟩


private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (s : State) (i n : Nat)
    (hs : Ready e a i s) (choice : (i = 15 ∧ n = 0) ∨ (i = 19 ∧ n = 44) ∨ (i = 23 ∧ n = 45)) :
    Runs e m a s n (finishLog e a i) := by
  have bound : n < 2^64 := by omega
  have room : i+3 < 27 := by omega
  let b := (put s 3 (addr n)).advancePC
  have h : Ready e a (i+1) b := hs.update 3 _ (by decide) (by decide)
  have index : get b 3 = addr n := by unfold b;rw [getNext,getPutSame _ _ _ (by decide)]
  have first : Fragment e s b (quiet e i) := by
    apply one (s := s) (i := ⟨i,by omega⟩) ha.1 (hs.mem.symm ▸ ha.2.loaded) hs.running hs.pc
    all_goals rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals first | rfl | exact Event.mk.injEq .. |>.mpr ⟨hs.pc,hs.sp,rfl,rfl⟩
  have pub : (instrs a.preset)[i+1]! = publish := by rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have zero : (instrs a.preset)[i+2]! = movZ 0 0 := by rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have retCode : (instrs a.preset)[i+3]! = retInst := by rcases choice with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  let val := addr n
  let c := (b.setMem (e.state.mem.write64 (addr a.out) val)).advancePC
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have loaded : e.prog.CodeLoaded b.mem := h.mem.symm ▸ ha.2.loaded
  have loaded' : e.prog.CodeLoaded c.mem :=
    codeAfterStore ha.1 he.outFits val ha.2.dataApart ha.2.loaded
  have pb := h.pc
  have pc : c.pc = pcAt e (i+2) :=
    advancePcAt (s := b.setMem (e.state.mem.write64 (addr a.out) val)) pb
  have pd : d.pc = pcAt e (i+3) := advancePcAt (s := put c 0 0) pc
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
  have hit := fetch (s := d) (i := ⟨i+3,by omega⟩) ha.1 loaded' pd
  simp only [retCode] at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e (i+3) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have second : Fragment e b c ⟨pcAt e (i+1),e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := b) (i := ⟨i+1,by omega⟩) ha.1 loaded h.running pb
    all_goals rw [pub]
    · rfl
    · rfl
    · exact store
    exact Event.mk.injEq .. |>.mpr ⟨pb,h.sp,congrArg (fun p => [DataAccess.mk true p 8])
        ((BitVec.add_zero (get b 2)).trans out),rfl⟩
  have third : Fragment e c d (quiet e (i+2)) := by
    apply one (s := c) (i := ⟨i+2,by omega⟩) ha.1 loaded' h.running pc
    all_goals rw [zero]
    · rfl
    · rfl
    · exact movZStep e.prog c 0 0
    · exact Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩
  refine ⟨f,first _ _ (second _ _ (third _ _ done)),⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_,?_,?_⟩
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

def rd (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [⟨false, addr p, 8⟩], none⟩

private theorem cmpImm (p : Program) (s : State) (n : Nat) (k : BitVec 12) :
    p.evalInst (.addSubImm .W64 .SUBS .xzr (r n) k false) s =
      (s.setPState (AddWithCarry64 (get s n) (~~~(k.zeroExtend 64)) true).2).advancePC := by rfl


def events (e : Env) (a : Args) (route : Path) : List Event :=
  match route with
  | .zero => rd e 0 (a.slot+8) :: quiet e 1 :: finishLog e a 15
  | .same => rd e 0 (a.slot+8) :: quiet e 1 :: rd e 2 (a.node+64) :: rd e 3 (a.slot+0) :: quiet e 4 :: quiet e 5 :: finishLog e a 23
  | .other => rd e 0 (a.slot+8) :: quiet e 1 :: rd e 2 (a.node+64) :: rd e 3 (a.slot+0) :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: finishLog e a 15
  | .unseen => rd e 0 (a.slot+8) :: quiet e 1 :: rd e 2 (a.node+64) :: rd e 3 (a.slot+0) :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: rd e 8 (a.node+272) :: quiet e 9 :: finishLog e a 19
  | .optimistic => rd e 0 (a.slot+8) :: quiet e 1 :: rd e 2 (a.node+64) :: rd e 3 (a.slot+0) :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: rd e 8 (a.node+272) :: quiet e 9 :: rd e 10 (a.node+208) :: quiet e 11 :: quiet e 12 :: finishLog e a 19
  | .invalid => rd e 0 (a.slot+8) :: quiet e 1 :: rd e 2 (a.node+64) :: rd e 3 (a.slot+0) :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: rd e 8 (a.node+272) :: quiet e 9 :: rd e 10 (a.node+208) :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: finishLog e a 23
  | .valid => rd e 0 (a.slot+8) :: quiet e 1 :: rd e 2 (a.node+64) :: rd e 3 (a.slot+0) :: quiet e 4 :: quiet e 5 :: quiet e 6 :: quiet e 7 :: rd e 8 (a.node+272) :: quiet e 9 :: rd e 10 (a.node+208) :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: finishLog e a 15

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (path m a)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (ref m a) (footprint e m a) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have nodeArg : get s0 0 = addr a.node := h.argRegs 0 (by simp [argsList])
  have slotArg : get s0 1 = addr a.slot := h.argRegs 1 (by simp [argsList])
  have output : get s0 2 = addr a.out := h.argRegs 2 (by simp [argsList])
  have h0 : Ready e a 0 s0 :=
    ⟨by simpa only [s0,pcAt,hi.offset] using h.pc,h.running,rfl,rfl,rfl,output,fun _ _ _ => rfl⟩
  rw [ref_eq,footprint]
  unfold path choose
  let s1 := (put s0 3 (index m a)).advancePC
  have h1 : Ready e a 1 s1 := h0.update 3 _ (by decide) (by decide)
  have w0 : Fragment e s0 s1 (rd e 0 (a.slot+8)) := by
    have ptr : get s0 1 + 8 = addr (a.slot+8) := by
      simp (config := {decide := true}) only [getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      exact (BitVec.ofNat_add ..).symm
    have perm : s0.mem.canRead (get s0 1 + 8) 8 = true := by
      rw [ptr]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr
        (addr_within_sub he.slotFit (by decide : 8+8 ≤ 16) hj)))
    apply one (s := s0) (i := ⟨0,by decide⟩) hi h.loaded h.running h0.pc rfl rfl
    · change e.prog.evalInst (field 3 1 8) s0 = _
      rw [loadField _ _ _ _ _ perm,ptr,show s0.mem = e.state.mem from rfl,uintRead e ha]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h0.pc,rfl,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩
  have w1 : Fragment e s1 (if index m a = 0 then s1.setPC (s1.pc+56) else s1.advancePC) (quiet e 1) := by
    apply one (s := s1) (i := ⟨1,by decide⟩) hi h.loaded h.running h1.pc rfl rfl
    · change e.prog.evalInst (.cbz .W64 false (r 3) 56) s1 = _
      have x : s1.readReg64 (r 3) = index m a := by
        change get s1 3 = _
        simp (config := {decide := true}) only [s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      simp [Program.evalInst,execInstWithSvc,State.readReg,x]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h1.pc,rfl,rfl,rfl⟩
  by_cases b1 : index m a = 0
  · rw [ite_eq_left b1] at w1 ⊢
    obtain ⟨f,walk,post⟩ := finish he ha _ 15 0 (h1.jump 15 56 (by decide)) (by decide)
    exact ⟨f,w0 _ _ (w1 _ _ (walk)),post⟩
  rw [ite_eq_right b1] at w1 ⊢
  let s2 := s1.advancePC
  have h2 : Ready e a 2 s2 := h1.next
  let s3 := (put s2 4 (blockSlot m a)).advancePC
  have h3 : Ready e a 3 s3 := h2.update 4 _ (by decide) (by decide)
  have w2 : Fragment e s2 s3 (rd e 2 (a.node+64)) := by
    have ptr : get s2 0 + 64 = addr (a.node+64) := by
      simp (config := {decide := true}) only [s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      exact (BitVec.ofNat_add ..).symm
    have perm : s2.mem.canRead (get s2 0 + 64) 8 = true := by
      rw [ptr]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl
        (addr_within_sub he.nodeFit (by decide : 64+8 ≤ 280) hj)))
    apply one (s := s2) (i := ⟨2,by decide⟩) hi h.loaded h.running h2.pc rfl rfl
    · change e.prog.evalInst (field 4 0 64) s2 = _
      rw [loadField _ _ _ _ _ perm,ptr,show s2.mem = e.state.mem from rfl,uintRead e ha]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h2.pc,rfl,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩
  let s4 := (put s3 5 (voteSlot m a)).advancePC
  have h4 : Ready e a 4 s4 := h3.update 5 _ (by decide) (by decide)
  have w3 : Fragment e s3 s4 (rd e 3 (a.slot+0)) := by
    have ptr : get s3 1 + 0 = addr (a.slot+0) := by
      simp (config := {decide := true}) only [s3,s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      exact (BitVec.ofNat_add ..).symm
    have perm : s3.mem.canRead (get s3 1 + 0) 8 = true := by
      rw [ptr]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inr
        (addr_within_sub he.slotFit (by decide : 0+8 ≤ 16) hj)))
    apply one (s := s3) (i := ⟨3,by decide⟩) hi h.loaded h.running h3.pc rfl rfl
    · change e.prog.evalInst (field 5 1 0) s3 = _
      rw [loadField _ _ _ _ _ perm,ptr,show s3.mem = e.state.mem from rfl,uintRead e ha]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h3.pc,rfl,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩
  let ps4 := (AddWithCarry64 (blockSlot m a) (~~~(voteSlot m a)) true).2
  let s5 := (s4.setPState ps4).advancePC
  have h5 : Ready e a 5 s5 := h4.flags ps4
  have w4 : Fragment e s4 s5 (quiet e 4) := by
    apply one (s := s4) (i := ⟨4,by decide⟩) hi h.loaded h.running h4.pc rfl rfl
    · have x : get s4 4 = blockSlot m a := by
        simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      unfold s5 ps4
      change e.prog.evalInst (regOp .SUBS .xzr (r 4) (r 5)) s4 = _
      have y : get s4 5 = voteSlot m a := by simp (config := {decide := true}) only [s4,getNext,getPutSame]
      rw [cmpStep,x,y]
    · exact Event.mk.injEq .. |>.mpr ⟨h4.pc,rfl,rfl,rfl⟩
  have w5 : Fragment e s5 (if blockSlot m a = voteSlot m a then s5.setPC (s5.pc+72) else s5.advancePC) (quiet e 5) := by
    apply one (s := s5) (i := ⟨5,by decide⟩) hi h.loaded h.running h5.pc rfl rfl
    · change (if ConditionHolds .EQ ps4 then s5.setPC (s5.pc+72) else s5.advancePC) = _
      unfold ps4
      rw [condEQ]
      simp
    · exact Event.mk.injEq .. |>.mpr ⟨h5.pc,rfl,rfl,rfl⟩
  by_cases b5 : blockSlot m a = voteSlot m a
  · rw [ite_eq_left b5] at w5 ⊢
    obtain ⟨f,walk,post⟩ := finish he ha _ 23 45 (h5.jump 23 72 (by decide)) (by decide)
    exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ (walk)))))),post⟩
  rw [ite_eq_right b5] at w5 ⊢
  let s6 := s5.advancePC
  have h6 : Ready e a 6 s6 := h5.next
  let ps6 := (AddWithCarry64 (index m a) (~~~(1)) true).2
  let s7 := (s6.setPState ps6).advancePC
  have h7 : Ready e a 7 s7 := h6.flags ps6
  have w6 : Fragment e s6 s7 (quiet e 6) := by
    apply one (s := s6) (i := ⟨6,by decide⟩) hi h.loaded h.running h6.pc rfl rfl
    · have x : get s6 3 = index m a := by
        simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      unfold s7 ps6
      change e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 3) 1 false) s6 = _
      rw [cmpImm,x];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h6.pc,rfl,rfl,rfl⟩
  have w7 : Fragment e s7 (if index m a ≠ 1 then s7.setPC (s7.pc+32) else s7.advancePC) (quiet e 7) := by
    apply one (s := s7) (i := ⟨7,by decide⟩) hi h.loaded h.running h7.pc rfl rfl
    · change (if ConditionHolds .NE ps6 then s7.setPC (s7.pc+32) else s7.advancePC) = _
      unfold ps6
      rw [condNE]
      simp
    · exact Event.mk.injEq .. |>.mpr ⟨h7.pc,rfl,rfl,rfl⟩
  by_cases b7 : index m a ≠ 1
  · rw [ite_eq_left b7] at w7 ⊢
    obtain ⟨f,walk,post⟩ := finish he ha _ 15 0 (h7.jump 15 32 (by decide)) (by decide)
    exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (walk)))))))),post⟩
  rw [ite_eq_right b7] at w7 ⊢
  let s8 := s7.advancePC
  have h8 : Ready e a 8 s8 := h7.next
  let s9 := (put s8 4 (verified m a)).advancePC
  have h9 : Ready e a 9 s9 := h8.update 4 _ (by decide) (by decide)
  have w8 : Fragment e s8 s9 (rd e 8 (a.node+272)) := by
    have ptr : get s8 0 + 272 = addr (a.node+272) := by
      simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      exact (BitVec.ofNat_add ..).symm
    have perm : s8.mem.canRead (get s8 0 + 272) 8 = true := by
      rw [ptr]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl
        (addr_within_sub he.nodeFit (by decide : 272+8 ≤ 280) hj)))
    apply one (s := s8) (i := ⟨8,by decide⟩) hi h.loaded h.running h8.pc rfl rfl
    · change e.prog.evalInst (field 4 0 272) s8 = _
      rw [loadField _ _ _ _ _ perm,ptr,show s8.mem = e.state.mem from rfl,uintRead e ha]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h8.pc,rfl,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩
  have w9 : Fragment e s9 (if verified m a = 0 then s9.setPC (s9.pc+40) else s9.advancePC) (quiet e 9) := by
    apply one (s := s9) (i := ⟨9,by decide⟩) hi h.loaded h.running h9.pc rfl rfl
    · change e.prog.evalInst (.cbz .W64 false (r 4) 40) s9 = _
      have x : s9.readReg64 (r 4) = verified m a := by
        change get s9 4 = _
        simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      simp [Program.evalInst,execInstWithSvc,State.readReg,x]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h9.pc,rfl,rfl,rfl⟩
  by_cases b9 : verified m a = 0
  · rw [ite_eq_left b9] at w9 ⊢
    obtain ⟨f,walk,post⟩ := finish he ha _ 19 44 (h9.jump 19 40 (by decide)) (by decide)
    exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (walk)))))))))),post⟩
  rw [ite_eq_right b9] at w9 ⊢
  let s10 := s9.advancePC
  have h10 : Ready e a 10 s10 := h9.next
  let s11 := (put s10 4 (status m a)).advancePC
  have h11 : Ready e a 11 s11 := h10.update 4 _ (by decide) (by decide)
  have w10 : Fragment e s10 s11 (rd e 10 (a.node+208)) := by
    have ptr : get s10 0 + 208 = addr (a.node+208) := by
      simp (config := {decide := true}) only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      exact (BitVec.ofNat_add ..).symm
    have perm : s10.mem.canRead (get s10 0 + 208) 8 = true := by
      rw [ptr]
      exact canRead8_of_canRead1 _ _ (fun _ hj => h.readPerm _ (Or.inl
        (addr_within_sub he.nodeFit (by decide : 208+8 ≤ 280) hj)))
    apply one (s := s10) (i := ⟨10,by decide⟩) hi h.loaded h.running h10.pc rfl rfl
    · change e.prog.evalInst (field 4 0 208) s10 = _
      rw [loadField _ _ _ _ _ perm,ptr,show s10.mem = e.state.mem from rfl,uintRead e ha]
      <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h10.pc,rfl,congrArg (fun p => [DataAccess.mk false p 8]) ptr,rfl⟩
  let ps11 := (AddWithCarry64 (status m a) (~~~(2)) true).2
  let s12 := (s11.setPState ps11).advancePC
  have h12 : Ready e a 12 s12 := h11.flags ps11
  have w11 : Fragment e s11 s12 (quiet e 11) := by
    apply one (s := s11) (i := ⟨11,by decide⟩) hi h.loaded h.running h11.pc rfl rfl
    · have x : get s11 4 = status m a := by
        simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      unfold s12 ps11
      change e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 4) 2 false) s11 = _
      rw [cmpImm,x];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h11.pc,rfl,rfl,rfl⟩
  have w12 : Fragment e s12 (if status m a = 2 then s12.setPC (s12.pc+28) else s12.advancePC) (quiet e 12) := by
    apply one (s := s12) (i := ⟨12,by decide⟩) hi h.loaded h.running h12.pc rfl rfl
    · change (if ConditionHolds .EQ ps11 then s12.setPC (s12.pc+28) else s12.advancePC) = _
      unfold ps11
      rw [condEQ]
      simp
    · exact Event.mk.injEq .. |>.mpr ⟨h12.pc,rfl,rfl,rfl⟩
  by_cases b12 : status m a = 2
  · rw [ite_eq_left b12] at w12 ⊢
    obtain ⟨f,walk,post⟩ := finish he ha _ 19 44 (h12.jump 19 28 (by decide)) (by decide)
    exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (w12 _ _ (walk))))))))))))),post⟩
  rw [ite_eq_right b12] at w12 ⊢
  let s13 := s12.advancePC
  have h13 : Ready e a 13 s13 := h12.next
  let ps13 := (AddWithCarry64 (status m a) (~~~(1)) true).2
  let s14 := (s13.setPState ps13).advancePC
  have h14 : Ready e a 14 s14 := h13.flags ps13
  have w13 : Fragment e s13 s14 (quiet e 13) := by
    apply one (s := s13) (i := ⟨13,by decide⟩) hi h.loaded h.running h13.pc rfl rfl
    · have x : get s13 4 = status m a := by
        simp (config := {decide := true}) only [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getNext,getPS,getPutOther,getPutSame,slotArg,nodeArg]
      unfold s14 ps13
      change e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 4) 1 false) s13 = _
      rw [cmpImm,x];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h13.pc,rfl,rfl,rfl⟩
  have w14 : Fragment e s14 (if status m a = 1 then s14.setPC (s14.pc+36) else s14.advancePC) (quiet e 14) := by
    apply one (s := s14) (i := ⟨14,by decide⟩) hi h.loaded h.running h14.pc rfl rfl
    · change (if ConditionHolds .EQ ps13 then s14.setPC (s14.pc+36) else s14.advancePC) = _
      unfold ps13
      rw [condEQ]
      simp
    · exact Event.mk.injEq .. |>.mpr ⟨h14.pc,rfl,rfl,rfl⟩
  by_cases b14 : status m a = 1
  · rw [ite_eq_left b14] at w14 ⊢
    obtain ⟨f,walk,post⟩ := finish he ha _ 23 45 (h14.jump 23 36 (by decide)) (by decide)
    exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (w12 _ _ (w13 _ _ (w14 _ _ (walk))))))))))))))),post⟩
  rw [ite_eq_right b14] at w14 ⊢
  let s15 := s14.advancePC
  have h15 : Ready e a 15 s15 := h14.next
  obtain ⟨f,walk,post⟩ := finish he ha _ 15 0 h15 (by decide)
  exact ⟨f,w0 _ _ (w1 _ _ (w2 _ _ (w3 _ _ (w4 _ _ (w5 _ _ (w6 _ _ (w7 _ _ (w8 _ _ (w9 _ _ (w10 _ _ (w11 _ _ (w12 _ _ (w13 _ _ (w14 _ _ (walk))))))))))))))),post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses, x = ⟨true,addr a.out,8⟩ ∨
    x = ⟨false,addr (a.slot+8),8⟩ ∨
    x = ⟨false,addr (a.node+64),8⟩ ∨
    x = ⟨false,addr (a.slot+0),8⟩ ∨
    x = ⟨false,addr (a.node+272),8⟩ ∨
    x = ⟨false,addr (a.node+208),8⟩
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
  rcases hs.accesses _ hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact addr_within_sub he.outFits (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inr (addr_within_sub he.slotFit (by decide : 8+8 ≤ 16) (List.mem_range.mp hj))
  · exact Or.inl (addr_within_sub he.nodeFit (by decide : 64+8 ≤ 280) (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.slotFit (by decide : 0+8 ≤ 16) (List.mem_range.mp hj))
  · exact Or.inl (addr_within_sub he.nodeFit (by decide : 272+8 ≤ 280) (List.mem_range.mp hj))
  · exact Or.inl (addr_within_sub he.nodeFit (by decide : 208+8 ≤ 280) (List.mem_range.mp hj))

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

abbrev ControlTrace := Lantern.Reference.VerifyAttestationPayloadStatus.ControlTrace machine controlExecution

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
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 108 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.node)).write 1 (addr sampleArgs.slot)).write 2 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 108
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 108 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 108),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]; exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 108 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108))]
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
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 108 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 280) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 16) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.VerifyAttestationPayloadStatus
