import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeRewardEntry
import LanternModels.ARM64.lantern_node_reward_entryImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeRewardEntry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeRewardEntry
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat := 10*a.count+24

abbrev words := lantern_node_reward_entry.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)

private abbrev offset : Instr := .addSubShift .W64 .ADD (r 12) (r 2) (r 11) .LSL 3

def instrs : Array Instr :=
  #[movZ 9 0, field 10 1 16, regOp .SUBS .xzr (r 9) (r 10), .bCond .CS 32,
    field 10 0 0, field 11 1 0, regOp .SUBS .xzr (r 10) (r 11), .bCond .EQ 60,
    immOp .ADD 0 0 24, immOp .ADD 9 9 1, .b (-36),
    field 11 1 0, field 12 1 8, regOp .SUBS .xzr (r 11) (r 12), .bCond .CS 52,
    offset, field 12 12 0, publish (r 11) 0 0, publish (r 12) 0 8,
    publish .xzr 0 16, immOp .ADD 10 9 1, .b 8, field 10 1 16,
    publish (r 9) 3 0, publish (r 10) 3 8, movZ 0 0, retInst, movZ 0 56, retInst]

theorem decoded (i : Fin 29) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 116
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 29} (pc : s.pc = pcAt e i.val) :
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

private theorem storeStep (p : Program) (s : State) (src : Reg) (base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (publish src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (s.readReg64 src))).advancePC := by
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
  have hsize : e.prog.code.length = 116 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 116 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 29}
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
  right : get s 1 = addr a.query
  balances : get s 2 = addr a.balances
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (n : Nat) (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    Post m a n (get f 0).toNat f.mem.read8

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 9 9 1) s = (put s 9 (get s 9 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩


def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

def finishLog (e : Env) (a : Args) :=
  [writeLog e 23 a.out,writeLog e 24 (a.out+8),quiet e 25,quiet e 26]

def missLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readLog e 11 a.query :: readLog e 12 (a.query+8) :: quiet e 13 :: quiet e 14 ::
  (if valid m a then quiet e 15 :: readLog e 16 (balanceAt m a) ::
    writeLog e 17 (slot a) :: writeLog e 18 (slot a+8) :: writeLog e 19 (slot a+16) ::
    quiet e 20 :: quiet e 21 :: finishLog e a
   else [quiet e 27,quiet e 28])

def scan (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → Nat → List Event
  | _, 0 => readLog e 1 (a.query+16) :: quiet e 2 :: quiet e 3 :: missLog e m a
  | i, n+1 =>
    readLog e 1 (a.query+16) :: quiet e 2 :: quiet e 3 ::
    readLog e 4 (atIndex a i) :: readLog e 5 a.query :: quiet e 6 :: quiet e 7 ::
      (if hit m a i then readLog e 22 (a.query+16) :: finishLog e a else
        quiet e 8 :: quiet e 9 :: quiet e 10 :: scan e m a (i+1) n)

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst = 10 ∨ dst = 11 ∨ dst = 12)
    (hi : i < 29) (op : instrs[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b ∧
      get b dst = addr (u64At m p) ∧ get b 9 = get s 9 ∧ get b 0 = get s 0 := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc,h.mem]
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ perm,loc,h.mem,uintRead e ha]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · refine ⟨⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_,?_⟩,?_,?_,?_⟩
    · rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.balances]
    · rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]
    all_goals rcases small with rfl|rfl|rfl <;> simp (config := {decide := true}) only [b,getNext,getPutSame,getPutOther]


private structure Writing (e : Env) (a : Args) (n : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e n
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  loaded : e.prog.CodeLoaded s.mem
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true

private theorem Ready.writing {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {i : Nat} {s : State} (h : Ready e a i s) : Writing e a i s := by
  refine ⟨h.pc,h.running,h.sp,h.fp,h.saved,h.mem.symm ▸ ha.2.loaded,?_⟩
  intro p hp
  rw [h.mem]
  exact (ha.2.writePerm p hp).2

private theorem store {e : Env} {s : State} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) {i : Nat} (h : Writing e a i s)
    (src : Reg) (base off p v : Nat) (hi : i < 29)
    (ins : instrs[i]! = publish src base (addr off))
    (loc : get s base + addr off = addr p) (val : s.readReg64 src = addr v)
    (hf : Fits p 8) (hv : v < 2^64) (allow : ∀ q, Within p 8 q → Writable a q) :
    let u := (s.setMem (s.mem.write64 (addr p) (addr v))).advancePC
    Fragment e s u (writeLog e i p) ∧ Writing e a (i+1) u ∧
      Write s.mem.read8 p v u.mem.read8 := by
  intro u
  have hw : s.mem.canWrite (get s base + addr off) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (allow _
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  refine ⟨?_,⟨advancePcAt (s := s.setMem _) h.pc,h.running,h.sp,h.fp,h.saved,?_,?_⟩,?_⟩
  · apply one (s := s) (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals simp only [ins]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ hw,loc,val]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) loc,rfl⟩
  · exact codeAfterStore ha.1 hf (addr v) (fun p hp => ha.2.dataApart p (allow p hp)) h.loaded
  · intro q hq
    change (s.mem.write64 (addr p) (addr v)).canWrite q 1 = true
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write q hq
  · exact ⟨⟨hv,(readLE_write64 s.mem p (addr v) hf).trans (Nat.mod_eq_of_lt hv)⟩,
      read8_write64_outside s.mem p hf (addr v)⟩

private theorem close {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {b : State} {k : Nat} (h : Writing e a k b)
    (n : Nat) (v : BitVec 16) (ok : Post m a n v.toNat b.mem.read8)
    (lim : k+1 < 29) (ins : instrs[k]! = movZ 0 v) (retI : instrs[k+1]! = retInst) :
    Runs e m a b n [quiet e k, quiet e (k+1)] := by
  let d := (put b 0 (v.zeroExtend 64)).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e (k+1) := advancePcAt (s := put b 0 _) h.pc
  have start : Fragment e b d (quiet e k) := by
    apply one (s := b) (i := ⟨k,by omega⟩) ha.1 h.loaded h.running h.pc
    all_goals simp only [ins]
    · rfl
    · rfl
    · exact movZStep e.prog b 0 v
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have saved (j : Nat) (lo : 18 ≤ j) (up : j ≤ 30) : get d j = get e.state j := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18))]
    exact h.saved j lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨k+1,lim⟩) ha.1 h.loaded pd
  simp only [retI] at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e (k+1) := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done
  refine ⟨f,start _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    have hv : (v.zeroExtend 64).toNat = v.toNat := by bv_omega
    rw [hv]
    exact ok

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {b : State} (h : Writing e a 23 b)
    (i n : Nat) (hi : i < 2^64) (hn : n < 2^64) (ix : get b 9 = addr i)
    (count : get b 10 = addr n) (out : get b 3 = addr a.out)
    (done : ∀ f g, Write b.mem.read8 a.out i f → Write f (a.out+8) n g → Post m a i Status.OK g) :
    Runs e m a b i (finishLog e a) := by
  have fit := he.outFits
  unfold Fits at fit
  obtain ⟨first,B,w⟩ := store ha h (r 9) 3 0 a.out i (by decide) rfl
    (by rw [out];exact BitVec.add_zero _) ix (by unfold Fits;omega) hi
    (fun q hq => Or.inr (by unfold Within at *;omega))
  obtain ⟨second,C,v⟩ := store ha B (r 10) 3 8 (a.out+8) n (by decide) rfl
    (by change get b 3 + _ = _;rw [out,← BitVec.ofNat_add]) count
    (by unfold Fits;omega) hn (fun q hq => Or.inr (by unfold Within at *;omega))
  obtain ⟨f,walk,post⟩ := close ha C i 0 (done _ _ w v) (by decide) rfl rfl
  exact ⟨f,first _ _ (second _ _ walk),post⟩


private theorem appendRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (ok : valid m a)
    {s : State} (h : Ready e a 17 s) (ix : get s 9 = addr a.count)
    (row : get s 0 = addr (slot a)) (key : get s 11 = addr (wanted m a))
    (amount : get s 12 = addr (balance m a).toNat) :
    Runs e m a s a.count (writeLog e 17 (slot a) :: writeLog e 18 (slot a+8) ::
      writeLog e 19 (slot a+16) :: quiet e 20 :: quiet e 21 :: finishLog e a) := by
  have hf := he.tableFit
  unfold Fits at hf
  have hl : a.table ≤ slot a := Nat.le_add_right _ _
  have hu : slot a + 24 ≤ a.table + extent a := by
    have := fitAt he (Nat.le_refl _)
    unfold slot atIndex
    omega
  obtain ⟨first,B,w⟩ := store ha (h.writing ha) (r 11) 0 0 (slot a) (wanted m a) (by decide) rfl
    (by rw [row];exact BitVec.add_zero _) key (by unfold Fits;omega)
    (by rw [wantedEq];exact SeenSize.u64At_lt _ _)
    (fun q hq => Or.inl (by unfold Within at *;omega))
  obtain ⟨second,C,x⟩ := store ha B (r 12) 0 8 (slot a+8) (balance m a).toNat (by decide) rfl
    (by change get s 0 + _ = _;rw [row,← BitVec.ofNat_add]) amount (by unfold Fits;omega)
    (by rw [balanceEq];exact SeenSize.u64At_lt _ _)
    (fun q hq => Or.inl (by unfold Within at *;omega))
  obtain ⟨third,D,y⟩ := store ha C .xzr 0 16 (slot a+16) 0 (by decide) rfl
    (by change get s 0 + _ = _;rw [row,← BitVec.ofNat_add]) rfl (by unfold Fits;omega)
    (by decide) (fun q hq => Or.inl (by unfold Within at *;omega))
  have resume (u : State) (rdy : Writing e a 20 u) (i : get u 9 = addr a.count)
      (out : get u 3 = addr a.out)
      (done : ∀ f g, Write u.mem.read8 a.out a.count f → Write f (a.out+8) (a.count+1) g →
        Post m a a.count Status.OK g) :
      Runs e m a u a.count (quiet e 20 :: quiet e 21 :: finishLog e a) := by
    let v := (put u 10 (addr (a.count+1))).advancePC
    let z := v.setPC (v.pc+8)
    have eval : e.prog.evalInst (immOp .ADD 10 9 1) u = v := by
      have add (p : Program) (b : State) : p.evalInst (immOp .ADD 10 9 1) b =
          (put b 10 (get b 9 + 1)).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
          State.readReg,addWithCarry64_false_res]
      rw [add,i,show addr a.count + 1 = addr (a.count+1) from (BitVec.ofNat_add ..).symm]
    have pv : v.pc = pcAt e 21 := advancePcAt (s := put u 10 _) rdy.pc
    have step : Fragment e u v (quiet e 20) :=
      one (s := u) (i := ⟨20,by decide⟩) ha.1 rdy.loaded rdy.running rdy.pc rfl rfl eval
        (Event.mk.injEq .. |>.mpr ⟨rdy.pc,rdy.sp,rfl,rfl⟩)
    have jump : Fragment e v z (quiet e 21) :=
      one (s := v) (t := z) (i := ⟨21,by decide⟩) ha.1 rdy.loaded rdy.running pv rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pv,rdy.sp,rfl,rfl⟩)
    have Z : Writing e a 23 z := by
      refine ⟨pcForward pv 8 (by decide),rdy.running,rdy.sp,rdy.fp,?_,rdy.loaded,rdy.write⟩
      intro j lo up
      simp only [z,v,getPc,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),rdy.saved j lo up]
    have bound := countBound he
    obtain ⟨f,walk,post⟩ := finish he ha Z a.count (a.count+1) (by omega) bound
      (by simp (config := {decide := true}) only [z,v,getPc,getNext,getPutOther,i])
      (by simp (config := {decide := true}) only [z,v,getPc,getNext,getPutSame])
      (by simp (config := {decide := true}) only [z,v,getPc,getNext,getPutOther,out]) done
    exact ⟨f,step _ _ (jump _ _ walk),post⟩
  have mw : s.mem.read8 = m := by rw [h.mem];exact funext ha.2.memory
  rw [mw] at w
  obtain ⟨f,walk,post⟩ := resume _ D ix h.out (fun _ _ => postAppend he ok w x y)
  exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩

private theorem fetchBalance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (ok : valid m a)
    {s : State} (h : Ready e a 15 s) (ix : get s 9 = addr a.count)
    (row : get s 0 = addr (slot a)) (key : get s 11 = addr (wanted m a)) :
    Runs e m a s a.count (quiet e 15 :: readLog e 16 (balanceAt m a) ::
      writeLog e 17 (slot a) :: writeLog e 18 (slot a+8) ::
      writeLog e 19 (slot a+16) :: quiet e 20 :: quiet e 21 :: finishLog e a) := by
  let b := (put s 12 (addr (balanceAt m a))).advancePC
  have add (p : Program) (x : State) : p.evalInst offset x =
      (put x 12 (get x 2 + (get x 11 <<< (3 : Nat)))).advancePC := by
    simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,shiftVal,shift64,
      State.readReg,addWithCarry64_false_res,offset]
  have eval : e.prog.evalInst offset s = b := by
    have sh : addr (wanted m a) <<< (3 : Nat) = addr (wanted m a * 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,wantedEq,NodeRewardEntry.word]
      rfl
    rw [add,h.balances,key,sh,← BitVec.ofNat_add]
    rfl
  have step : Fragment e s b (quiet e 15) :=
    one (s := s) (i := ⟨15,by decide⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc rfl rfl eval
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have B : Ready e a 16 b := by
    refine ⟨advancePcAt (s := put s 12 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.balances]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 12 < 18)),h.saved j lo up]
  obtain ⟨read,C,v,i,rw0⟩ := readStep ha B 12 12 0 (balanceAt m a) (by decide) (by decide) rfl
    (by simp (config := {decide := true}) only [b,getNext,getPutSame];exact BitVec.add_zero _)
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.balancesFit
      (show wanted m a*8+8 ≤ a.length*8 by unfold valid at ok;omega) hj)))
  obtain ⟨f,walk,post⟩ := appendRow he ha ok C
    (i.trans (by simp (config := {decide := true}) only [b,getNext,getPutOther,ix]))
    (rw0.trans (by simp (config := {decide := true}) only [b,getNext,getPutOther,row]))
    (by simp (config := {decide := true}) only [b,getNext,getPutOther,key]) (by rw [balanceEq];exact v)
  exact ⟨f,step _ _ (read _ _ walk),post⟩

private theorem miss {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) {s : State} (h : Ready e a 11 s)
    (ix : get s 9 = addr a.count) (row : get s 0 = addr (slot a)) :
    Runs e m a s a.count (missLog e m a) := by
  let x := addr (u64At m a.query)
  let y := addr (u64At m (a.query+8))
  let b := (put s 11 x).advancePC
  let c := (put b 12 y).advancePC
  let t := (c.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
  obtain ⟨first,B,_,ixB,rowB⟩ := readStep ha h 11 1 0 a.query (by decide) (by decide) rfl
    (by rw [h.right];exact BitVec.add_zero _) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 0+8 ≤ 24) hj)))
  obtain ⟨second,C,_,ixC,rowC⟩ := readStep ha (s := b) B 12 1 8 (a.query+8) (by decide) (by decide) rfl
    (by rw [B.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 8+8 ≤ 24) hj)))
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 11) (r 12)) c = t := by
    rw [cmpStep]
    simp (config := {decide := true}) only [t,b,c,getNext,getPutOther,getPutSame,x,y]
  have pt : t.pc = pcAt e 14 := advancePcAt (s := c.setPState _) C.pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have third : Fragment e c t (quiet e 13) :=
    one (s := c) (i := ⟨13,by decide⟩) ha.1 loaded h.running C.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e t (e.prog.evalInst (.bCond .CS 52) t) (quiet e 14) :=
    one (s := t) (i := ⟨14,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .CS 52) t =
      if valid m a then t.advancePC else t.setPC (t.pc+52) := by
    change (if (AddWithCarry64 x (~~~y) true).2.c then t.setPC (t.pc+52) else t.advancePC) = _
    rw [subC]
    have yy : y.toNat = a.length := (NodeRewardEntry.word _ _).trans he.lengthEq
    simp only [decide_eq_true_eq,x,NodeRewardEntry.word,valid,wantedEq,yy,← Nat.not_lt,ite_not]
  rw [branch] at fourth
  unfold missLog
  by_cases ok : valid m a
  · rw [ite_eq_left ok] at fourth ⊢
    have T : Ready e a 15 t.advancePC :=
      ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,C.right,C.balances,C.out,C.saved⟩
    obtain ⟨f,walk,post⟩ := fetchBalance he ha ok T (ixC.trans (ixB.trans ix))
      (rowC.trans (rowB.trans row))
      (by simp (config := {decide := true}) only [t,b,c,getNext,getPS,getPutSame,getPutOther,x,wantedEq])
    exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩
  · rw [ite_eq_right ok] at fourth ⊢
    have T : Ready e a 27 (t.setPC (t.pc+52)) :=
      ⟨pcForward pt 52 (by decide),h.running,h.mem,h.sp,h.fp,C.right,C.balances,C.out,C.saved⟩
    have mem : (t.setPC (t.pc+52)).mem.read8 = m := by
      rw [T.mem]; exact funext ha.2.memory
    obtain ⟨f,walk,post⟩ := close ha (T.writing ha) a.count 56 (by rw [mem];exact postMiss m a ok)
      (by decide) rfl rfl
    exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩

private theorem advance {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (i n : Nat)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 8 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a (i+1) n)
      (quiet e 8 :: quiet e 9 :: quiet e 10 :: scan e m a (i+1) n) := by
  let c := (put s 0 (addr (atIndex a (i+1)))).advancePC
  let d := (put c 9 (addr (i+1))).advancePC
  let t := d.setPC (d.pc + (-36))
  have add : e.prog.evalInst (immOp .ADD 0 0 24) s = c := by
    have eq (p : Program) (b : State) : p.evalInst (immOp .ADD 0 0 24) b =
        (put b 0 (get b 0 + addr 24)).advancePC := by
      simp [Program.evalInst,execInstWithSvc,evalAddSub,State.writeReg,
        State.readReg,addWithCarry64_false_res]
      <;> rfl
    rw [eq,row,← BitVec.ofNat_add,nextIndex]
  have inc : e.prog.evalInst (immOp .ADD 9 9 1) c = d := by
    have x : get c 9 = addr i := by
      simp only [c,getNext,getPutOther _ _ _ _ (by decide : 9#5 ≠ 0#5)]
      exact ix
    rw [bump,x,show addr i + 1 = addr (i+1) from (BitVec.ofNat_add ..).symm]
  have pc : c.pc = pcAt e 9 := advancePcAt (s := put s 0 _) h.pc
  have pd : d.pc = pcAt e 10 := advancePcAt (s := put c 9 _) pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have second : Fragment e s c (quiet e 8) :=
    one (s := s) (i := ⟨8,by decide⟩) ha.1 loaded h.running h.pc rfl rfl add
      (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  have third : Fragment e c d (quiet e 9) :=
    one (s := c) (i := ⟨9,by decide⟩) ha.1 loaded h.running pc rfl rfl inc
      (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e d t (quiet e 10) :=
    one (s := d) (t := t) (i := ⟨10,by decide⟩) ha.1 loaded h.running pd rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩)
  have T : Ready e a 1 t := by
    refine ⟨pcForward pd (-36) (by decide),h.running,h.mem,h.sp,h.fp,?_,?_,?_,?_⟩
    · simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutOther,h.balances]
    · simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [t,d,c,getPc,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),h.saved j lo up]
  obtain ⟨f,walk,post⟩ := next t T
    (by simp (config := {decide := true}) only [t,d,getPc,getNext,getPutSame])
    (by simp (config := {decide := true}) only [t,d,c,getPc,getNext,getPutSame,getPutOther])
  exact ⟨f,second _ _ (third _ _ (fourth _ _ walk)),post⟩


private theorem inspectRow {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (i n : Nat) (lt : i < a.count)
    (next : ∀ t, Ready e a 1 t → get t 9 = addr (i+1) → get t 0 = addr (atIndex a (i+1)) →
      Runs e m a t (search m a (i+1) n) (scan e m a (i+1) n))
    (s : State) (h : Ready e a 4 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a i (n+1))
      (readLog e 4 (atIndex a i) :: readLog e 5 a.query :: quiet e 6 :: quiet e 7 ::
        (if hit m a i then readLog e 22 (a.query+16) :: finishLog e a else
          quiet e 8 :: quiet e 9 :: quiet e 10 :: scan e m a (i+1) n)) := by
  let x := addr (u64At m (atIndex a i))
  let y := addr (u64At m a.query)
  let b := (put s 10 x).advancePC
  let c := (put b 11 y).advancePC
  let t := (c.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
  obtain ⟨first,B,_,ixB,_⟩ := readStep ha h 10 0 0 (atIndex a i) (by decide) (by decide) rfl
    (by rw [row];exact BitVec.add_zero _) (fun _ hj => Or.inl (addr_within_sub he.tableFit
      (show i*24+8 ≤ extent a by have := fitAt he (Nat.le_of_lt lt); omega) hj))
  obtain ⟨second,C,_,ixC,_⟩ := readStep ha (s := b) B 11 1 0 a.query (by decide) (by decide) rfl
    (by rw [B.right];exact BitVec.add_zero _) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 0+8 ≤ 24) hj)))
  have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 11)) c = t := by
    rw [cmpStep]
    simp (config := {decide := true}) only [t,b,c,getNext,getPutOther,getPutSame,x,y]
  have pt : t.pc = pcAt e 7 := advancePcAt (s := c.setPState _) C.pc
  have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
  have third : Fragment e c t (quiet e 6) :=
    one (s := c) (i := ⟨6,by decide⟩) ha.1 loaded h.running C.pc rfl rfl cmp
      (Event.mk.injEq .. |>.mpr ⟨C.pc,h.sp,rfl,rfl⟩)
  have fourth : Fragment e t (e.prog.evalInst (.bCond .EQ 60) t) (quiet e 7) :=
    one (s := t) (i := ⟨7,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
  have branch : e.prog.evalInst (.bCond .EQ 60) t =
      if hit m a i then t.setPC (t.pc+60) else t.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 then _ else _) = _
    simp only [condEQ,decide_eq_true_eq,x,y,← BitVec.toNat_inj,NodeRewardEntry.word,hit]
  rw [branch] at fourth
  rw [more]
  have index : get t 9 = addr i := ixC.trans (ixB.trans ix)
  by_cases same : hit m a i
  · rw [ite_eq_left same] at fourth
    rw [ite_eq_left same,ite_eq_left same]
    have T : Ready e a 22 (t.setPC (t.pc+60)) :=
      ⟨pcForward pt 60 (by decide),h.running,h.mem,h.sp,h.fp,C.right,C.balances,C.out,C.saved⟩
    obtain ⟨read,R,val,ixR,_⟩ := readStep ha T 10 1 16 (a.query+16) (by decide) (by decide) rfl
      (by rw [T.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 16+8 ≤ 24) hj)))
    have bound := countBound he
    obtain ⟨f,walk,post⟩ := finish he ha (R.writing ha) i a.count (by omega) (by omega)
      (ixR.trans index) (val.trans (congrArg addr he.countEq)) R.out (by
        intro f g w v
        rw [R.mem,show e.state.mem.read8 = m from funext ha.2.memory] at w
        exact postHit he lt w v)
    exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ (read _ _ walk)))),post⟩
  · rw [ite_eq_right same] at fourth
    rw [ite_eq_right same,ite_eq_right same]
    have T : Ready e a 8 t.advancePC :=
      ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,C.right,C.balances,C.out,C.saved⟩
    have loc : get t.advancePC 0 = addr (atIndex a i) := by
      simp (config := {decide := true}) only [t,b,c,getNext,getPS,getPutOther,row]
    obtain ⟨f,walk,post⟩ := advance ha i n next _ T index loc
    exact ⟨f,first _ _ (second _ _ (third _ _ (fourth _ _ walk))),post⟩

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n i : Nat) (total : i+n = a.count)
    (s : State) (h : Ready e a 1 s) (ix : get s 9 = addr i) (row : get s 0 = addr (atIndex a i)) :
    Runs e m a s (search m a i n) (scan e m a i n) := by
  induction n generalizing i s with
  | _ =>
    let x := addr i
    let y := addr (u64At m (a.query+16))
    let b := (put s 10 y).advancePC
    let t := (b.setPState (AddWithCarry64 x (~~~y) true).2).advancePC
    obtain ⟨first,B,v,ixB,rowB⟩ := readStep ha h 10 1 16 (a.query+16) (by decide) (by decide) rfl
      (by rw [h.right,← BitVec.ofNat_add]) (fun _ hj => Or.inr (Or.inl (addr_within_sub he.queryFit (by decide : 16+8 ≤ 24) hj)))
    have cmp : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) b = t := by
      rw [cmpStep]
      simp (config := {decide := true}) only [t,b,getNext,getPutOther,getPutSame,ix,x]
    have pt : t.pc = pcAt e 3 := advancePcAt (s := b.setPState _) B.pc
    have loaded : e.prog.CodeLoaded s.mem := h.mem.symm ▸ ha.2.loaded
    have second : Fragment e b t (quiet e 2) :=
      one (s := b) (i := ⟨2,by decide⟩) ha.1 loaded h.running B.pc rfl rfl cmp
        (Event.mk.injEq .. |>.mpr ⟨B.pc,h.sp,rfl,rfl⟩)
    have third : Fragment e t (e.prog.evalInst (.bCond .CS 32) t) (quiet e 3) :=
      one (s := t) (i := ⟨3,by decide⟩) ha.1 loaded h.running pt rfl rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨pt,h.sp,rfl,rfl⟩)
    have branch : e.prog.evalInst (.bCond .CS 32) t =
        if i < a.count then t.advancePC else t.setPC (t.pc+32) := by
      change (if (AddWithCarry64 x (~~~y) true).2.c then t.setPC (t.pc+32) else t.advancePC) = _
      have bound := countBound he
      have xx : x.toNat = i := Nat.mod_eq_of_lt (by omega)
      have yy : y.toNat = a.count := (NodeRewardEntry.word _ _).trans he.countEq
      rw [subC]
      simp only [decide_eq_true_eq,xx,yy,← Nat.not_lt,ite_not]
    rw [branch] at third
    rw [scan]
    first
    | (have no : ¬i < a.count := by omega
       rw [ite_eq_right no] at third
       have T : Ready e a 11 (t.setPC (t.pc+32)) :=
         ⟨pcForward pt 32 (by decide),h.running,h.mem,h.sp,h.fp,B.right,B.balances,B.out,B.saved⟩
       have ei : i = a.count := by omega
       subst i
       obtain ⟨f,walk,post⟩ := miss he ha T (ixB.trans ix) (rowB.trans row)
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)
    | (rename_i k ih
       have lt : i < a.count := by omega
       rw [ite_eq_left lt] at third
       have T : Ready e a 4 t.advancePC :=
         ⟨advancePcAt pt,h.running,h.mem,h.sp,h.fp,B.right,B.balances,B.out,B.saved⟩
       obtain ⟨f,walk,post⟩ := inspectRow he ha i k lt (ih (i+1) (by omega)) _ T
         (ixB.trans ix) (rowB.trans row)
       exact ⟨f,first _ _ (second _ _ (third _ _ walk)),post⟩)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: scan e m a 0 a.count


theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s := (put e.state 9 0).advancePC
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have first : Fragment e e.state s (quiet e 0) :=
    one (s := e.state) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      (movZStep e.prog e.state 9 0) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  have ready : Ready e a 1 s := by
    refine ⟨advancePcAt (s := put e.state 9 0) pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_,?_⟩
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (1#5) ≠ 9#5)]
      exact ha.2.argRegs 1 (by simp [argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (2#5) ≠ 9#5)]
      exact ha.2.argRegs 2 (by simp [argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (3#5) ≠ 9#5)]
      exact ha.2.argRegs 3 (by simp [argsList])
    · intro j lo up
      simp only [s,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18))]
  obtain ⟨f,walk,post⟩ := loop he ha a.count 0 (Nat.zero_add _) s ready
    (by simp only [s,getNext,getPutSame _ 9 _ (by decide)]; rfl)
    (by simp (config := {decide := true}) only [s,getNext,getPutOther]; simp only [atIndex,Nat.zero_mul,Nat.add_zero]; exact ha.2.argRegs 0 (by simp [argsList]))
  rw [ref_eq]
  exact ⟨f,first _ _ walk,post⟩

private inductive Allowed (a : Args) : DataAccess → Prop
  | out (d : Nat) (ok : d+8 ≤ 16) : Allowed a ⟨true,addr (a.out+d),8⟩
  | row (d : Nat) (ok : d+8 ≤ extent a) : Allowed a ⟨false,addr (a.table+d),8⟩
  | query (d : Nat) (ok : d+8 ≤ 24) : Allowed a ⟨false,addr (a.query+d),8⟩
  | bal (d : Nat) (ok : d+8 ≤ a.length*8) : Allowed a ⟨false,addr (a.balances+d),8⟩
  | update (d : Nat) (ok : d+8 ≤ extent a) : Allowed a ⟨true,addr (a.table+d),8⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    Allowed a x
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, Allowed a x) :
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


private theorem Safe.weaken {e : Env} {a : Args} {l : List Event} {fuel n : Nat}
    (h : Safe e a l fuel) (le : fuel ≤ n) : Safe e a l n :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩

private theorem Safe.read {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Allowed a ⟨false,addr p,8⟩) :
    Safe e a (readLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => (List.mem_singleton.mp hx).symm ▸ ok)

private theorem Safe.write {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i p : Nat) (ok : Allowed a ⟨true,addr p,8⟩) :
    Safe e a (writeLog e i p :: l) (fuel+1) :=
  h.add i _ (fun _ hx => (List.mem_singleton.mp hx).symm ▸ ok)


private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (d k : Nat) (fit : d+k ≤ a.count) :
    Safe e a (scan e m a d k) (10*k+23) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have endOK : Safe e a (finishLog e a) 4 :=
    (((nil.skip 26).skip 25).write 24 _ (.out 8 (by decide))).write 23 _ (.out 0 (by decide))
  have start {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
    ((h.skip 3).skip 2).read 1 _ (.query 16 (by decide))
  induction k generalizing d with
  | zero =>
    rw [scan]
    unfold missLog
    have missHead {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      (((h.skip 14).skip 13).read 12 _ (.query 8 (by decide))).read 11 _ (.query 0 (by decide))
    split
    · rename_i ok
      have lim := fitAt he (Nat.le_refl _)
      have w0 := (endOK.skip 21).skip 20
      have step (d : Nat) (hd : d+8 ≤ 24) : Allowed a ⟨true,addr (slot a+d),8⟩ := by
        unfold slot atIndex
        rw [Nat.add_assoc]
        exact .update _ (by omega)
      have w1 := ((w0.write 19 _ (step 16 (by decide))).write 18 _ (step 8 (by decide))).write 17 _ (step 0 (by decide))
      have w2 := (w1.read 16 _ (.bal (wanted m a*8) (by unfold valid at ok;omega))).skip 15
      exact (start (missHead w2)).weaken (by decide)
    · exact (start (missHead ((nil.skip 28).skip 27))).weaken (by decide)
  | succ k ih =>
    have tail := ih (d+1) (by omega)
    have extend {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      start ((((h.skip 7).skip 6).read 5 _ (.query 0 (by decide))).read 4 _
        (.row (d*24) (by have := fitAt he (by omega : d ≤ a.count); omega)))
    rw [scan]
    split
    · exact (extend (endOK.read 22 _ (.query 16 (by decide)))).weaken (by omega)
    · exact (extend (((tail.skip 10).skip 9).skip 8)).weaken (by omega)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) :=
  (safe e m a he 0 a.count (by omega)).skip 0

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  cases hs.accesses _ hx with
  | out d ok => exact Or.inr (addr_within_sub he.outFits ok (List.mem_range.mp hj))
  | row d ok => exact Or.inl (addr_within_sub he.tableFit ok (List.mem_range.mp hj))
  | query d ok => exact Or.inr (Or.inl (addr_within_sub he.queryFit ok (List.mem_range.mp hj)))
  | bal d ok => exact Or.inr (Or.inr (addr_within_sub he.balancesFit ok (List.mem_range.mp hj)))
  | update d ok => exact Or.inl (addr_within_sub he.tableFit ok (List.mem_range.mp hj))

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,post⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨post, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => post.frame he q hq,
    fun bad p _ => congrFun (post.rollback bad) p, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have fields (p n d : Nat) (ok : d+8 ≤ n) (fit : Fits p n)
      (region : ∀ q, Within p n q → contract.readable m₁ a q) :
      u64At m₁ (p+d) = u64At m₂ (p+d) := by
    apply GetMaxPayloadGasLimit.u64At_congr
    intro j hj
    apply hm _ _ (fun h => h)
    rw [show addr (p+d+j) = addr (p+d) + addr j from BitVec.ofNat_add ..]
    exact region _ (addr_within_sub fit ok hj)
  have key : u64At m₁ a.query = u64At m₂ a.query :=
    fields a.query _ 0 (by decide) he.queryFit (fun _ h => Or.inr (Or.inl h))
  have agree (i : Nat) (lt : i < a.count) : hit m₁ a i ↔ hit m₂ a i := by
    have row := fields a.table _ (i*24) (by have := fitAt he (Nat.le_of_lt lt);omega)
      he.tableFit (fun _ h => Or.inl h)
    unfold hit atIndex
    rw [row,key]
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      scan e₁ m₁ a d k = scan e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp [scan,readLog,quiet,finishLog,writeLog,missLog,valid,balanceAt,wantedEq,key,pcAt,hp.1,hp.2.2.2.2.2.1]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := agree d (by omega)
      simp only [scan,readLog,quiet,finishLog,writeLog,missLog,valid,balanceAt,wantedEq,key,pcAt,hp.1,hp.2.2.2.2.2.1,eq,same]
  have all := aux a.count 0 (by omega)
  simp only [footprint,all,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeRewardEntry.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 0, 0⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q.toNat = 0x2010000 then 1 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 116 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.table)).write 1 (addr sampleArgs.query)).write 2 (addr sampleArgs.balances)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 116
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 116 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 116),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 116 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116))]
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
      | 0 | 1 | 2 | 3 => rfl
      | _ + 4 => change _ < 4 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 12336) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 116 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 12336) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 24) ∨ (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 0) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 12336) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 16) at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NodeRewardEntry
