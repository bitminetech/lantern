import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternReference.PtcVote
import LanternModels.ARM64.lantern_ptc_voteImage

import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.PtcVote

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
abbrev contract := spec
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)

abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) := 12 + 32 * size a
def words (p : Preset) := if p = .minimal then lantern_ptc_vote.words1 else lantern_ptc_vote.words0
def limit (p : Preset) : Nat := if p = .minimal then 16 else 512
def disp (p : Preset) (k : Nat) := 288 + k * (limit p / 8)
theorem sizeLimit (a : Args) : limit a.preset = size a := by
  rcases a with ⟨p,_,_,_,_⟩; cases p <;> rfl

abbrev loadOff (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
abbrev Enc (p : Preset) (i : Nat) (op : Instr) :=
  i < (words p).size ∧ decode (words p)[i]! = some op




abbrev memberOp : Instr := .ldr .W64 .X64 false (r 8) (.RegOffset (r 1) (r 6) .UXTX 3)
abbrev readByte (n : Nat) : Instr := .ldr .W32 .B8 false (r 13) (.Offset (r 12) (addr n))
abbrev writeByte (n : Nat) : Instr := .str .B8 (r 13) (.Offset (r 12) (addr n))
abbrev merge (j : Nat) : Instr := .logicalShift .W32 .ORR (r 13) (r 13) (r j) .LSL 0
abbrev clearBit : Instr := .logicalShift .W32 .BIC (r 13) (r 13) (r 11) .LSL 0
abbrev selectMask : Instr := .condSelect .W32 .CSEL (r 14) (r 11) .xzr .NE
abbrev cmpImm (j n : Nat) : Instr :=
  .addSubImm .W64 .SUBS .xzr (r j) (BitVec.ofNat 12 n) false
abbrev instruction (p : Preset) (i : Nat) : Instr := (#[
  .logicalShift .W64 .ORR (r 15) .xzr (r 3) .LSL 0,loadOff 3 2 8,loadOff 4 2 16,
  loadOff 5 2 24,loadOff 2 2 0,movZ 6 0,movZ 7 0,cmpImm 6 (limit p),.bCond .CS 124,
  memberOp,regOp .SUBS .xzr (r 8) (r 2),.bCond .NE 104,immOp .ADD 7 7 1,
  .cbz .W64 false (r 5) 96,lsr 9 6 3,.logicalImm .W64 .AND (r 10) (r 6) 7,movZ 11 1,
  .dataProc2 .W64 .LSLV (r 11) (r 11) (r 10),regOp .ADD (r 12) (r 0) (r 9),
  readByte (disp p 0),merge 11,writeByte (disp p 0),
  readByte (disp p 2),merge 11,writeByte (disp p 2),
  readByte (disp p 1),clearBit,cmpImm 3 0,selectMask,merge 14,writeByte (disp p 1),
  readByte (disp p 3),clearBit,cmpImm 4 0,selectMask,merge 14,writeByte (disp p 3),
  immOp .ADD 6 6 1,.b (-124),publish (r 7) 15 0,movZ 0 0,retInst] : Array Instr)[i]!

theorem op (p : Preset) (i : Fin 42) : Enc p i.val (instruction p i.val) := by
  cases p <;> decide +revert

def program (e : Env) (p : Preset) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Preset) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * (words p).size
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.preset ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

theorem fetch {e : Env} {p : Preset} (h : Image e p) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Nat} {op : Instr} (enc : Enc p i op) (pc : s.pc = pcAt e i) :
    e.prog.fetchMem s.mem s.pc = some op := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i, enc.1⟩]
  have ix : i < (words p).size := enc.1
  simpa only [getElem!_pos (words p) i ix] using enc.2

theorem getPS (s : State) (p : PState) (i : Nat) : get (s.setPState p) i = get s i := rfl



theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (loadOff dst base off) s =
      (put s dst (s.mem.read64 (get s base + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem codeAfterStore {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * (words p).size := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * (words p).size := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

theorem one {e : Env} {s t : State} {ev : Event} {i : Nat} {op : Instr}
    {p : Preset} (hi : Image e p) (enc : Enc p i op) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i) (noRet : isReturn op = false)
    (noCall : isCall op = false)
    (step : e.prog.evalInst op s = t)
    (observed : event op s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc enc hp) noRet noCall
  rw [step, show e.mkEvent op s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩



def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    Post m a (get f 0).toNat f.mem.read8

theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩


theorem storeStep (p : Program) (s : State) (src : Reg) (base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (publish src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (s.readReg64 src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  <;> rfl

theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k : Nat) (src : Reg) (base off p n : Nat) (pc : b.pc = pcAt e k)
    (op : Enc a.preset k (publish src base (addr off))) (ptr : get b base + addr off = addr p)
    (value : b.readReg64 src = addr n) (bound : n < 2^64) (hf : Fits p 8)
    (perm : ∀ q, Writable a q → b.mem.canWrite q 1 = true)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    let c := (b.setMem (b.mem.write64 (addr p) (addr n))).advancePC
    Fragment e b c (writeLog e k p) ∧ e.prog.CodeLoaded c.mem ∧ Write b.mem.read8 p n c.mem.read8 := by
  intro c
  have store : e.prog.evalInst (publish src base (addr off)) b = c := by
    have hc : b.mem.canWrite (get b base + addr off) 8 = true := by
      rw [ptr]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => perm _
        (allow _ (addr_within_sub hf (by decide : 0 + 8 ≤ 8) hj)))
    rw [storeStep _ _ _ _ _ hc,ptr,value]
  refine ⟨?_,codeAfterStore ha.1 hf _ (fun q h => ha.2.dataApart q (allow q h)) loaded,?_,?_⟩
  · apply one ha.1 op loaded run pc
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · exact ⟨bound,(readLE_write64 b.mem p (addr n) hf).trans (Nat.mod_eq_of_lt bound)⟩
  · exact read8_write64_outside _ _ hf _



theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {c : State} {k : Nat} (run : c.status = .Running)
    (pc : c.pc = pcAt e k) (loaded2 : e.prog.CodeLoaded c.mem)
    (sp : c.sp = e.state.sp) (fp : floatingState c = floatingState e.state)
    (saved0 : ∀ j, 18 ≤ j → j ≤ 30 → get c j = get e.state j) (status : BitVec 16)
    (enc : Enc a.preset k (movZ 0 status)) (lastOp : Enc a.preset (k+1) retInst)
    (ok : Post m a (status.zeroExtend 64).toNat c.mem.read8) :
    Runs e m a c [quiet e k,quiet e (k+1)] := by
  let d := (put c 0 (status.zeroExtend 64)).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (k+1) := advancePcAt (s := put c 0 (status.zeroExtend 64)) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact saved0 k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) ha.1 loaded2 lastOp pd
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) run
    fetched (by rfl) (by rw [last]; exact run)
  have obs : e.mkEvent retInst d = quiet e (k+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e k) :=
    one (s := c) ha.1 enc loaded2 run pc rfl rfl
      (movZStep e.prog c 0 status) (Event.mk.injEq .. |>.mpr ⟨pc,sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨rfl,sp,?_,?_⟩,fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok
theorem loadWord {e : Env} {a : Args} {s : State} {d b i off p v : Nat}
    (hi : Image e a.preset) (loaded : e.prog.CodeLoaded s.mem) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (pc : s.pc = pcAt e i)
    (op : Enc a.preset i (loadOff d b (addr off))) (loc : get s b + addr off = addr p)
    (read : s.mem.canRead (addr p) 8 = true) (val : u64At s.mem.read8 p = v) :
    Fragment e s (put s d (addr v)).advancePC (readLog e i p) := by
  have word : s.mem.read64 (addr p) = addr v := by
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),← val,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (GetBalanceAfterWithdrawals.u64At_lt _ _)]
  apply one hi op loaded run pc rfl rfl
  · rw [loadField _ _ _ _ _ (loc.symm ▸ read),loc,word]
  · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩

theorem stepPtr (p : Program) (s : State) (d b : Nat) (n : BitVec 12) :
    p.evalInst (immOp .ADD d b n) s = (put s d (get s b + n.zeroExtend 64)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,State.readReg,
    addWithCarry64_false_res] <;> rfl

theorem regPC (s : State) (p : BitVec 64) (i : Nat) : get (s.setPC p) i = get s i := rfl

theorem memGet (s : State) (v : Arm64.Memory) (k : Nat) : get (s.setMem v) k = get s k := rfl

theorem permission {b : Arm64.Memory} {a : Args} (p v : BitVec 64)
    (read : ∀ q, Readable a q → b.canRead q 1 = true)
    (write : ∀ q, Writable a q → b.canWrite q 1 = true) :
    (∀ q, Readable a q → (b.write64 p v).canRead q 1 = true) ∧
    (∀ q, Writable a q → (b.write64 p v).canWrite q 1 = true) := by
  constructor
  · intro q hq
    have hp := read q hq
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] at hp ⊢
    exact ⟨hp.1,isLazyFree_write64_false _ _ _ _ hp.2⟩
  · intro q hq
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write64] using write q hq


theorem codeAfterByte {e : Env} {p : Preset} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 1) (v : BitVec 8) (apart : ∀ p, Within out 1 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write8 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 4 * (words p).size := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 1 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 4 * (words p).size := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write8_ne _ v (by intro eq;apply hout;rw [eq];exact inRange (b:=out) (n:=1) (i:=0) hf (by decide))]
  · rwa [perm_write8]
  · exact isLazyFree_write8_false _ _ _ _ hl

theorem bytePerm {b : Arm64.Memory} {a : Args} (p : BitVec 64) (v : BitVec 8)
    (read : ∀ q, Readable a q → b.canRead q 1 = true)
    (write : ∀ q, Writable a q → b.canWrite q 1 = true) :
    (∀ q, Readable a q → (b.write8 p v).canRead q 1 = true) ∧
    (∀ q, Writable a q → (b.write8 p v).canWrite q 1 = true) := by
  constructor
  · intro q hq
    have hp := read q hq
    simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write8] at hp ⊢
    exact ⟨hp.1,isLazyFree_write8_false _ _ _ _ hp.2⟩
  · intro q hq
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,perm_write8] using write q hq


def octetLog (e : Env) (i : Nat) (w : Bool) (p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨w,addr p,1⟩],none⟩



structure At (e : Env) (a : Args) (s : State) (k : Nat) : Prop where
  pc : s.pc = pcAt e k
  code : e.prog.CodeLoaded s.mem
  run : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  read : ∀ q, Readable a q → s.mem.canRead q 1 = true
  write : ∀ q, Writable a q → s.mem.canWrite q 1 = true

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k : Nat}

theorem At.putNext (h : At e a s k) (i : Nat) (v : BitVec 64) (small : i < 18) :
    At e a (put s i v).advancePC (k+1) :=
  ⟨advancePcAt (s := put s i v) h.pc,h.code,h.run,h.sp,h.fp,fun j lo hi => by
    rw [getNext,getPutOther _ _ _ _ (apartReg lo hi small)];exact h.saved j lo hi,h.read,h.write⟩

theorem At.jump (h : At e a s k) (j : Nat) : At e a (s.setPC (pcAt e j)) j :=
  ⟨rfl,h.code,h.run,h.sp,h.fp,fun i l u => by rw [regPC];exact h.saved i l u,h.read,h.write⟩

theorem At.memNext (h : At e a s k) (buf : Arm64.Memory) (code : e.prog.CodeLoaded buf)
    (read : ∀ q, Readable a q → buf.canRead q 1 = true)
    (write : ∀ q, Writable a q → buf.canWrite q 1 = true) :
    At e a (s.setMem buf).advancePC (k+1) := by
  refine ⟨advancePcAt (s := s.setMem buf) h.pc,code,h.run,h.sp,h.fp,?_,read,write⟩
  intro j l u
  simp only [getNext,memGet,h.saved j l u]

end Lantern.ARM64.PtcVote
