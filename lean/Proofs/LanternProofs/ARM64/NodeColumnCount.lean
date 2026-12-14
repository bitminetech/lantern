import LanternReference.GetMaxPayloadGasLimit
import LanternReference.NodeColumnCount
import LanternModels.ARM64.lantern_node_column_countImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.NodeColumnCount

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeColumnCount
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 5*128+8

abbrev words := lantern_node_column_count.words0


private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)
private def publish : Instr := .str .X64 (r 11) (.Offset (r 1) 0)

def instrs : Array Instr :=
  #[movZ 11 0, field 9 0 0, .cbz .W64 false (r 9) 20,
    immOp .SUB 10 9 1, .logicalShift .W64 .AND (r 9) (r 9) (r 10) .LSL 0,
    immOp .ADD 11 11 1, .b (-16),
    field 9 0 8, .cbz .W64 false (r 9) 20,
    immOp .SUB 10 9 1, .logicalShift .W64 .AND (r 9) (r 9) (r 10) .LSL 0,
    immOp .ADD 11 11 1, .b (-16), publish, movZ 0 0, retInst]

theorem decoded (i : Fin 16) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 64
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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 16} (pc : s.pc = pcAt e i.val) :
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
    (hc : s.mem.canWrite (get s 1) 8 = true) :
    p.evalInst publish s = (s.setMem (s.mem.write64 (get s 1) (get s 11))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 1#5)) 8 = true at hc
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
  have hsize : e.prog.code.length = 64 := by
    rw [h.prog, program, ofWords_code_length]
    decide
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
  right : get s 0 = addr a.columns
  out : get s 1 = addr a.out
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

private theorem bump (p : Program) (s : State) :
    p.evalInst (immOp .ADD 11 11 1) s = (put s 11 (get s 11 + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res]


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
    have perm : b.mem.canWrite (get b 1) 8 = true := by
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
        ((BitVec.add_zero (get b 1)).trans out),rfl⟩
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

def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

private theorem subtract (p : Program) (s : State) :
    p.evalInst (immOp .SUB 10 9 1) s = (put s 10 (get s 9 - 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg]
  have h := subResult (s.readReg64 (r 9)) (1 : BitVec 64)
  change (AddWithCarry64 _ 18446744073709551614#64 true).1 = _ at h
  rw [h]
  rfl

private abbrev maskOp : Instr := .logicalShift .W64 .AND (r 9) (r 9) (r 10) .LSL 0

private theorem maskStep (p : Program) (s : State) :
    p.evalInst maskOp s = (put s 9 (get s 9 &&& get s 10)).advancePC := by
  simp [maskOp,Program.evalInst, execInstWithSvc, State.writeReg, State.readReg,
    evalLogical, shiftVal, shift64]

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (off p : Nat)
    (hi : i < 16) (op : instrs[i]! = field 9 0 (addr off))
    (loc : get s 0 + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Within a.columns 16 (addr p + addr j)) :
    let b := (put s 9 (addr (u64At m p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b ∧
      get b 9 = addr (u64At m p) ∧ get b 11 = get s 11 := by
  intro b
  have perm : s.mem.canRead (get s 0 + addr off) 8 = true := by
    rw [loc,h.mem]
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 (h.mem.symm ▸ ha.2.loaded) h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ perm,loc,h.mem,uintRead e ha]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · refine ⟨⟨advancePcAt (s := put s 9 _) h.pc,h.running,h.mem,h.sp,h.fp,?_,?_,?_⟩,?_,?_⟩
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.right]
    · simp (config := {decide := true}) only [b,getNext,getPutOther,h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show 9 < 18 by decide)),h.saved j lo up]
    all_goals simp (config := {decide := true}) only [b,getNext,getPutSame,getPutOther]



private theorem silent {e : Env} {s t : State} {i : Nat} {op : Instr}
    (hi : Image e) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (sp : s.sp = e.state.sp) (hp : s.pc = pcAt e i) (idx : i < 16)
    (inst : instrs[i]! = op)
    (noRet : isReturn op = false) (noCall : isCall op = false)
    (step : e.prog.evalInst op s = t)
    (obs : event op s = ⟨s.pc,s.sp,[],none⟩) : Fragment e s t (quiet e i) := by
  apply one (i := ⟨i,idx⟩) hi hc hr hp
  all_goals simp only [inst]
  · exact noRet
  · exact noCall
  · exact step
  · rw [obs,sp,hp]; rfl

def scan (e : Env) (i : Nat) : Nat → List Event → List Event
  | 0, tail => quiet e i :: tail
  | n+1, tail => quiet e i :: quiet e (i+1) :: quiet e (i+2) :: quiet e (i+3) ::
      quiet e (i+4) :: scan e i n tail

private theorem loop {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (i : Nat) (hi : i = 2 ∨ i = 8) (result : Nat)
    (tail : List Event) (n : Nat) (v : BitVec 64) (hv : count v = n) (acc : Nat)
    (next : ∀ t, Ready e a (i+5) t → get t 11 = addr (acc+n) → Runs e m a t result tail)
    (s : State) (hs : Ready e a i s) (reg : get s 9 = v) (cnt : get s 11 = addr acc) :
    Runs e m a s result (scan e i n tail) := by
  induction n generalizing acc v s with
  | _ =>
    have loaded : e.prog.CodeLoaded s.mem := hs.mem.symm ▸ ha.2.loaded
    let branch := if v = 0 then s.setPC (s.pc+20) else s.advancePC
    have br : e.prog.evalInst (.cbz .W64 false (r 9) 20) s = branch := by
      change s.readReg64 (r 9) = _ at reg
      simp [Program.evalInst,execInstWithSvc,State.readReg,reg,branch]
    have first : Fragment e s branch (quiet e i) :=
      silent ha.1 loaded hs.running hs.sp hs.pc (by omega)
        (by rcases hi with rfl|rfl <;> rfl) rfl rfl br rfl
    rw [scan]
    first
    | have zero : v = 0 := EthLib.Base.BitVec.toNat_cpop_eq_zero_iff.mp hv
      simp only [branch,zero,ite_true] at first
      have ready : Ready e a (i+5) (s.setPC (s.pc+20)) :=
        ⟨pcForward hs.pc 20 (by rcases hi with rfl|rfl <;> decide),
          hs.running,hs.mem,hs.sp,hs.fp,hs.right,hs.out,hs.saved⟩
      obtain ⟨f,w,post⟩ := next _ ready cnt
      exact ⟨f,first _ _ w,post⟩
    | rename_i n ih
      have nz : v ≠ 0 := fun h => Nat.succ_ne_zero n
        (hv.symm.trans (EthLib.Base.BitVec.toNat_cpop_eq_zero_iff.mpr h))
      simp only [branch,ite_eq_right nz] at first
      let b := s.advancePC
      let c := (put b 10 (v-1)).advancePC
      let d := (put c 9 (v &&& (v-1))).advancePC
      let u := (put d 11 (addr (acc+1))).advancePC
      let t := u.setPC (u.pc+(-16))
      have pb : b.pc = pcAt e (i+1) := advancePcAt hs.pc
      have pc : c.pc = pcAt e (i+2) := advancePcAt (s := put b 10 _) pb
      have pd : d.pc = pcAt e (i+3) := advancePcAt (s := put c 9 _) pc
      have pu : u.pc = pcAt e (i+4) := advancePcAt (s := put d 11 _) pd
      have sub : e.prog.evalInst (immOp .SUB 10 9 1) b = c := by rw [subtract,getNext,reg]
      have mask : e.prog.evalInst maskOp c = d := by
        simp (config := {decide := true}) only [maskStep,d,c,b,getNext,getPutOther,getPutSame,reg]
      have inc : e.prog.evalInst (immOp .ADD 11 11 1) d = u := by
        simp (config := {decide := true}) only [bump,u,d,c,b,getNext,getPutOther,cnt,
          show addr acc + 1 = addr (acc+1) from (BitVec.ofNat_add ..).symm]
      have part1 : Fragment e b c (quiet e (i+1)) :=
        silent (s := b) ha.1 loaded hs.running hs.sp pb (by omega)
          (by rcases hi with rfl|rfl <;> rfl) rfl rfl sub rfl
      have part2 : Fragment e c d (quiet e (i+2)) :=
        silent (s := c) ha.1 loaded hs.running hs.sp pc (by omega)
          (by rcases hi with rfl|rfl <;> rfl) rfl rfl mask rfl
      have part3 : Fragment e d u (quiet e (i+3)) :=
        silent (s := d) ha.1 loaded hs.running hs.sp pd (by omega)
          (by rcases hi with rfl|rfl <;> rfl) rfl rfl inc rfl
      have part4 : Fragment e u t (quiet e (i+4)) :=
        silent (s := u) ha.1 loaded hs.running hs.sp pu (by omega)
          (by rcases hi with rfl|rfl <;> rfl) rfl rfl (show e.prog.evalInst (.b (-16)) u = t from rfl) rfl
      have ready : Ready e a i t := by
        refine ⟨pcForward pu (-16) (by rcases hi with rfl|rfl <;> decide),hs.running,
          hs.mem,hs.sp,hs.fp,?_,?_,?_⟩
        · simp (config := {decide := true}) only [t,u,d,c,b,getPc,getNext,getPutOther,hs.right]
        · simp (config := {decide := true}) only [t,u,d,c,b,getPc,getNext,getPutOther,hs.out]
        · intro j lo up
          simp only [t,u,d,c,b,getPc,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18)),
            getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
            getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),hs.saved j lo up]
      have dec : count (v &&& (v-1)) = n := Nat.succ.inj ((clearOne v nz).trans hv)
      obtain ⟨f,w,post⟩ := ih _ dec (acc+1) (by rw [show acc+1+n = acc+(n+1) by omega];exact next) t ready
        (by simp (config := {decide := true}) only [t,u,d,getPc,getNext,getPutSame,getPutOther])
        (by simp (config := {decide := true}) only [t,u,getPc,getNext,getPutSame])
      exact ⟨f,first _ _ (part1 _ _ (part2 _ _ (part3 _ _ (part4 _ _ w)))),post⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 a.columns ::
    scan e 2 (count (word m a.columns)) (readLog e 7 (a.columns+8) ::
      scan e 8 (count (word m (a.columns+8))) (finishLog e a))

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (ref m a) (footprint e m a) := by
  let s := (put e.state 11 0).advancePC
  have pc : e.state.pc = pcAt e 0 := by simpa [pcAt,ha.1.offset] using ha.2.pc
  have first : Fragment e e.state s (quiet e 0) :=
    one (s := e.state) (i := ⟨0,by decide⟩) ha.1 ha.2.loaded ha.2.running pc rfl rfl
      (movZStep e.prog e.state 11 0) (Event.mk.injEq .. |>.mpr ⟨pc,rfl,rfl,rfl⟩)
  have ready : Ready e a 1 s := by
    refine ⟨advancePcAt (s := put e.state 11 0) pc,ha.2.running,rfl,rfl,rfl,?_,?_,?_⟩
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (0#5) ≠ 11#5)]
      exact ha.2.argRegs 0 (by simp [argsList])
    · simp only [s,getNext,getPutOther _ _ _ _ (by decide : (1#5) ≠ 11#5)]
      exact ha.2.argRegs 1 (by simp [argsList])
    · intro j lo up
      simp only [s,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 11 < 18))]
  obtain ⟨readLow,hb,low,cnt⟩ := readStep ha ready 0 a.columns (by decide) rfl
    (by rw [ready.right];exact BitVec.add_zero _)
    (fun _ hj => addr_within_sub he.columnsFit (by decide : 0 + 8 ≤ 16) hj)
  have init : get s 11 = addr 0 := by simp (config := {decide := true}) only [s,getNext,getPutSame]
  have low' := low.trans (word_eq m a.columns).symm
  suffices start : ∀ b, Ready e a 2 b → get b 9 = word m a.columns → get b 11 = addr 0 →
      Runs e m a b (ref m a) (scan e 2 (count (word m a.columns)) (readLog e 7 (a.columns+8) ::
        scan e 8 (count (word m (a.columns+8))) (finishLog e a))) by
    obtain ⟨f,w,post⟩ := start _ hb low' (cnt.trans init)
    exact ⟨f,first _ _ (readLow _ _ w), post⟩
  intro b B lo z
  refine loop ha 2 (by decide) _ _ _ _ rfl 0 ?_ b B lo z
  intro t T lc
  rw [Nat.zero_add] at lc
  obtain ⟨readHigh,hc,high,cnt'⟩ := readStep ha T 8 (a.columns+8) (by decide) rfl
    (by rw [T.right,← BitVec.ofNat_add])
    (fun _ hj => addr_within_sub he.columnsFit (by decide : 8 + 8 ≤ 16) hj)
  have high' := high.trans (word_eq m (a.columns+8)).symm
  have done : ∀ u, Ready e a 13 u → get u 11 = addr (count (word m a.columns) +
      count (word m (a.columns+8))) → Runs e m a u (ref m a) (finishLog e a) := by
    intro u U total
    rw [← ref_eq] at total
    exact finish he ha u U _ (by have := bound m a;omega) total
  obtain ⟨f,w,post⟩ := loop ha 8 (by decide) _ _ _ _ rfl _ done _ hc high' (cnt'.trans lc)
  exact ⟨f,readHigh _ _ w,post⟩

private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ ∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.columns+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ ∃ d, d+8 ≤ 16 ∧ x = ⟨false,addr (a.columns+d),8⟩) :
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
    Safe e a (readLog e i (a.columns+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩)

private theorem safeFinish (e : Env) (a : Args) :
    Safe e a (finishLog e a) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip 15).skip 14
  exact tail.add 13 [⟨true,addr a.out,8⟩] (by simp)

private theorem Safe.scanBits {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i n : Nat) : Safe e a (scan e i n l) (fuel+5*n+1) := by
  induction n with
  | zero => exact h.skip _
  | succ n ih =>
    rw [scan,show fuel+5*(n+1)+1 = fuel+5*n+1+1+1+1+1+1 by omega]
    exact (((((ih.skip _).skip _).skip _).skip _).skip _)

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (_ : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have hi := (safeFinish e a).scanBits 8 (count (word m (a.columns+8)))
  have lo := (hi.query 7 8 (by decide)).scanBits 2 (count (word m a.columns))
  have h := (lo.query 1 0 (by decide)).skip 0
  refine ⟨h.sp,h.silent,h.accesses,h.steps.trans ?_⟩
  have hb := bound m a
  rw [ref_eq] at hb
  unfold stepBound
  omega

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact addr_within_sub he.columnsFit hd (List.mem_range.mp hj)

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
  have lo := sameWord (m₂ := m₂) (fun q h => hm q (left h) (fun h => h)) he.first
  have hi := sameWord (m₂ := m₂) (fun q h => hm q (right h) (fun h => h)) he.second
  have aux (i n : Nat) (l : List Event) : scan e₁ i n l = scan e₂ i n l := by
    induction n <;> simp_all only [scan,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  simp only [footprint,lo,hi,aux,quiet,readLog,finishLog,pcAt,hp.1,hp.2.2.2.2.2.1]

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

abbrev ControlTrace := Lantern.Reference.NodeColumnCount.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.mainnet, 0x2000038, 0x2100000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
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
    regs := (RegFile.empty.write 0 (addr sampleArgs.columns)).write 1 (addr sampleArgs.out)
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
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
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
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 16) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
      exact (samplePerm) q (by omega)


end Lantern.ARM64.NodeColumnCount
