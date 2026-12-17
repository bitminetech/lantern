import LanternProofs.ARM64.lantern_node_size.Steps
import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.ValidateMergeBlock
import LanternModels.ARM64.lantern_validate_merge_blockImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_validate_merge_block

open Lantern.Proofs.SeenSize (addr_exact)
open Lantern.Proofs.ValidateMergeBlock
open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsl add adds cbnz)
open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ValidateMergeBlock
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

private abbrev contract := spec

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) := 86
abbrev Shape := Preset
abbrev shape (a : Args) := a.preset
def words : Shape → Array (BitVec 32)
  | .mainnet => lantern_validate_merge_block.words0
  | .minimal => lantern_validate_merge_block.words1
def lengthOf (_ : Shape) := 109

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)


def instruction (p : Shape) : Nat → Instr
  | 0 => field 4 0 88
  | 1 => add 4 4 0 0
  | 2 => field 5 4 (addr (payloadField p))
  | 3 => add 4 4 5 0
  | 4 => field 5 3 984
  | 5 => .cbz .W64 true (r 5) 324
  | 6 => field 5 3 992
  | 7 => .cbz .W64 true (r 5) 316
  | 8 => field 5 3 1000
  | 9 => .cbz .W64 true (r 5) 308
  | 10 => field 5 3 1008
  | 11 => .cbz .W64 true (r 5) 300
  | 12 => .cbz .W64 false (r 1) 288
  | 13 => .cbz .W64 false (r 2) 284
  | 14 => field 5 4 8
  | 15 => field 6 1 0
  | 16 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 17 => .bCond .NE 268
  | 18 => field 5 4 16
  | 19 => field 6 1 8
  | 20 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 21 => .bCond .NE 252
  | 22 => field 5 4 24
  | 23 => field 6 1 16
  | 24 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 25 => .bCond .NE 236
  | 26 => field 5 4 32
  | 27 => field 6 1 24
  | 28 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 29 => .bCond .NE 220
  | 30 => field 5 1 32
  | 31 => field 6 2 0
  | 32 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 33 => .bCond .NE 204
  | 34 => field 5 1 40
  | 35 => field 6 2 8
  | 36 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 37 => .bCond .NE 188
  | 38 => field 5 1 48
  | 39 => field 6 2 16
  | 40 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 41 => .bCond .NE 172
  | 42 => field 5 1 56
  | 43 => field 6 2 24
  | 44 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 45 => .bCond .NE 156
  | 46 => field 5 1 88
  | 47 => field 6 3 976
  | 48 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 49 => .bCond .CC 140
  | 50 => .bCond .NE 60
  | 51 => field 5 1 80
  | 52 => field 6 3 968
  | 53 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 54 => .bCond .CC 120
  | 55 => .bCond .NE 40
  | 56 => field 5 1 72
  | 57 => field 6 3 960
  | 58 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 59 => .bCond .CC 100
  | 60 => .bCond .NE 20
  | 61 => field 5 1 64
  | 62 => field 6 3 952
  | 63 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 64 => .bCond .CC 80
  | 65 => field 5 2 88
  | 66 => field 6 3 976
  | 67 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 68 => .bCond .CC 156
  | 69 => .bCond .NE 60
  | 70 => field 5 2 80
  | 71 => field 6 3 968
  | 72 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 73 => .bCond .CC 136
  | 74 => .bCond .NE 40
  | 75 => field 5 2 72
  | 76 => field 6 3 960
  | 77 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 78 => .bCond .CC 116
  | 79 => .bCond .NE 20
  | 80 => field 5 2 64
  | 81 => field 6 3 952
  | 82 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 83 => .bCond .CC 96
  | 84 => movZ 0 47
  | 85 => retInst
  | 86 => field 5 0 8
  | 87 => lsr 5 5 (ComputeEpochAtSlot.log2SlotsPerEpoch p)
  | 88 => field 6 3 1016
  | 89 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 90 => .bCond .CC (-24)
  | 91 => field 5 4 8
  | 92 => field 6 3 984
  | 93 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 94 => .bCond .NE (-40)
  | 95 => field 5 4 16
  | 96 => field 6 3 992
  | 97 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 98 => .bCond .NE (-56)
  | 99 => field 5 4 24
  | 100 => field 6 3 1000
  | 101 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 102 => .bCond .NE (-72)
  | 103 => field 5 4 32
  | 104 => field 6 3 1008
  | 105 => .addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0
  | 106 => .bCond .NE (-88)
  | 107 => movZ 0 0
  | 108 => retInst
  | _ => retInst

theorem decoded (p : Shape) (i : Fin (lengthOf p)) : decode (words p)[i.val]! = some (instruction p i.val) := by
  cases p <;> decide +revert

def program (e : Env) (p : Shape) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 4 * lengthOf p
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e (shape a) ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

def floatingState (s : State) := (s.vregs, s.fpsr)

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := State
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.state
  samePublic := SamePublic

private theorem fetch {e : Env} {p : Shape} (h : Image e p) {s : State}
    (placed : e.prog.CodeLoaded s.mem) {i : Fin (lengthOf p)} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instruction p i.val) := by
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


private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {p : Shape} {i : Fin (lengthOf p)}
    (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e i.val) (noRet : isReturn (instruction p i.val) = false)
    (noCall : isCall (instruction p i.val) = false)
    (step : e.prog.evalInst (instruction p i.val) s = t)
    (observed : event (instruction p i.val) s = ev) : Fragment e s t ev := by
  intro f events walk
  have hw := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := events)
    hr (fetch hi hc hp) noRet noCall
  rw [step, show e.mkEvent (instruction p i.val) s = ev by rw [hi.mkEvent, observed]] at hw
  exact hw walk

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k; induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1; induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1; simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private structure Stable (e : Env) (b : Arm64.Memory) : Prop where
  loaded : e.prog.CodeLoaded b
  perm : ∀ q, b.perm q = e.state.mem.perm q
  lazyOk : ∀ q, e.state.mem.isLazyFree q = false → b.isLazyFree q = false

private theorem uintRead (b : Arm64.Memory) (p : Nat) :
    b.read64 (addr p) = addr (u64At b.read8 p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At b b.read8 (fun _ => rfl), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt b.read8 p)]

private structure Ready (e : Env) (_a : Args) (i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  mem : Stable e s.mem
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩


def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (log : List Event) : Prop :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine.returned e f ∧ f.status = .Running ∧
      (∀ x, f.mem.perm x = e.state.mem.perm x) ∧
      (∀ x, e.state.mem.isLazyFree x = false → f.mem.isLazyFree x = false)) ∧
    Post m a (get f 0).toNat f.mem.read8

private theorem apartReg {k j : Nat} (lo : 18 ≤ k) (hi : k ≤ 30) (small : j < 18) :
    BitVec.ofNat 5 k ≠ BitVec.ofNat 5 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega


def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst < 18)
    (hi : i < lengthOf (shape a)) (op : instruction (shape a) i = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At s.mem.read8 p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc]
    apply canRead_of_perm_mono h.mem.perm h.mem.lazyOk
    exact canRead8_of_canRead1 _ _ (fun j hj => ha.2.readPerm _ (permit j hj))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 h.mem.loaded h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ perm,loc,uintRead]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.mem,h.sp,h.fp,?_⟩
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]



private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.mem,h.sp,h.fp,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.mem,h.sp,h.fp,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (p : PState) : Ready e a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.mem,h.sp,h.fp,h.saved⟩



private theorem single {e : Env} {s t : State} {ev : Event} {p : Shape} {k : Nat}
    (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
    (hp : s.pc = pcAt e k) (lim : k < lengthOf p) (op : Instr)
    (eq : instruction p k = op)
    (noRet : isReturn op = false) (noCall : isCall op = false)
    (step : e.prog.evalInst op s = t) (observed : event op s = ev) : Fragment e s t ev := by
  apply one (i := ⟨k,lim⟩) hi hc hr hp
  all_goals simp only [eq];assumption

private theorem natEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.low = e.state.sp
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)) :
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
private theorem Safe.io {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (w : Bool) (p n : Nat)
    (perm : ∀ j, j < n → if w then Writable a (addr p + addr j) else Readable a (addr p + addr j)) :
    Safe e a (⟨pcAt e i,e.state.sp,[⟨w,addr p,n⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  cases w
  · exact .inr ⟨p,n,perm,rfl⟩
  · exact .inl ⟨p,n,perm,rfl⟩
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩





private theorem finishOk {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 107 b)
    (ok : Post m a 0 b.mem.read8) : Runs e m a b [quiet e 107, quiet e 108] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 108 := advancePcAt (s := put b 0 0) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨108,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 108 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 108 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 107) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;decide) (movZ 0 0)
      (by rfl) rfl rfl
      (movZStep e.prog b 0 0) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok





private theorem finishBad {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (b : State) (h : Ready e a 84 b)
    (ok : Post m a 47 b.mem.read8) : Runs e m a b [quiet e 84, quiet e 85] := by
  have pc := h.pc
  have loaded : e.prog.CodeLoaded b.mem := h.mem.loaded
  let d := (put b 0 47).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 85 := advancePcAt (s := put b 0 47) pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get b k = get b k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact h.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨85,by unfold lengthOf;decide⟩) ha.1 loaded pd
  rw [show instruction (shape a) 85 = retInst by rfl] at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    fetched (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 85 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e b d (quiet e 84) :=
    single ha.1 loaded h.running pc (by unfold lengthOf;decide) (movZ 0 47)
      (by rfl) rfl rfl
      (movZStep e.prog b 0 47) (Event.mk.injEq .. |>.mpr ⟨pc,h.sp,rfl,rfl⟩)
  refine ⟨f,third _ _ done,⟨⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,h.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact h.mem.perm
  · exact h.mem.lazyOk
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact ok





theorem condBranch (p : Program) (s : State) (cc : CondCode) (disp : BitVec 64)
    (take : Bool) (hc : ConditionHolds cc s.pstate = take) :
    p.evalInst (.bCond cc disp) s = s.setPC (if take then s.pc + disp else s.pc + 4) := by
  cases take <;> simp [put,State.writeReg,Program.evalInst, execInstWithSvc, State.advancePC, State.setPC, hc]


private theorem thenRun {e : Env} {a : Args} {m : Lantern.Reference.Memory} {b t : State}
    {ev : Event} {l : List Event} (st : Fragment e b t ev) (rest : Runs e m a t l) :
    Runs e m a b (ev :: l) := by
  obtain ⟨f,walk,post⟩ := rest
  exact ⟨f,st _ _ walk,post⟩




private theorem subZero (x y : BitVec 64) : x-y = 0 ↔ x = y := by bv_omega


private theorem Ready.setReg {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) (rd : Nat) (v : BitVec 64) (small : rd < 18) :
    Ready e a (i+1) (put s rd v).advancePC := by
  refine ⟨advancePcAt (s := put s rd v) h.pc,h.running,h.mem,h.sp,h.fp,?_⟩
  intro j lo up
  simp only [getNext,getPutOther _ _ _ _ (apartReg lo up small)]
  exact h.saved j lo up

private theorem compareNE {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    ConditionHolds .NE (AddWithCarry64 (addr x) (~~~(addr y)) true).2 = decide (x ≠ y) := by
  change (!(AddWithCarry64 (addr x) (~~~(addr y)) true).2.z) = _
  rw [subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq,ne_eq,subZero,natEq _ _ hx hy]

private theorem compareLT {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    ConditionHolds .CC (AddWithCarry64 (addr x) (~~~(addr y)) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 (addr x) (~~~(addr y)) true).2.c) = _
  rw [subC,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  by_cases h : x < y
  · rw [decide_eq_false (Nat.not_le.mpr h), decide_eq_true h]; rfl
  · rw [decide_eq_true (Nat.le_of_not_lt h), decide_eq_false h]; rfl

private theorem ifZero (p : Program) (s : State) (rd : Nat) (disp : BitVec 64)
    {x : Nat} (value : get s rd = addr x) (bound : x < 2^64) :
    p.evalInst (.cbz .W64 false (r rd) disp) s =
      s.setPC (if decide (x = 0) then s.pc + disp else s.pc + 4) := by
  have h : s.readReg64 (r rd) = addr x := value
  have eq : addr x = 0#64 ↔ x = 0 := natEq _ _ bound (show 0 < 2^64 by decide)
  by_cases hz : x = 0 <;> simp [Program.evalInst,execInstWithSvc,State.readReg,h,eq,hz,State.advancePC,State.setPC]

private theorem ifNonzero (p : Program) (s : State) (rd : Nat) (disp : BitVec 64)
    {x : Nat} (value : get s rd = addr x) (bound : x < 2^64) :
    p.evalInst (.cbz .W64 true (r rd) disp) s =
      s.setPC (if decide (x ≠ 0) then s.pc + disp else s.pc + 4) := by
  have h : s.readReg64 (r rd) = addr x := value
  have eq : addr x = 0#64 ↔ x = 0 := natEq _ _ bound (show 0 < 2^64 by decide)
  by_cases hz : x = 0 <;> simp [Program.evalInst,execInstWithSvc,State.readReg,h,eq,hz,State.advancePC,State.setPC]

def pathBad (e : Env) :=
  quiet e 84 :: quiet e 85 ::
    []

def pathOk (e : Env) :=
  quiet e 107 :: quiet e 108 ::
    []

def pathOverride3 (e : Env) (a : Args) :=
  readLog e 103 ((payload a)+32) :: readLog e 104 (a.config+1008) :: quiet e 105 :: quiet e 106 ::
    (if a.payloadHash.w3 ≠ a.overrideHash.w3 then pathBad e else pathOk e)

def pathOverride2 (e : Env) (a : Args) :=
  readLog e 99 ((payload a)+24) :: readLog e 100 (a.config+1000) :: quiet e 101 :: quiet e 102 ::
    (if a.payloadHash.w2 ≠ a.overrideHash.w2 then pathBad e else pathOverride3 e a)

def pathOverride1 (e : Env) (a : Args) :=
  readLog e 95 ((payload a)+16) :: readLog e 96 (a.config+992) :: quiet e 97 :: quiet e 98 ::
    (if a.payloadHash.w1 ≠ a.overrideHash.w1 then pathBad e else pathOverride2 e a)

def pathOverride0 (e : Env) (a : Args) :=
  readLog e 91 ((payload a)+8) :: readLog e 92 (a.config+984) :: quiet e 93 :: quiet e 94 ::
    (if a.payloadHash.w0 ≠ a.overrideHash.w0 then pathBad e else pathOverride1 e a)

def pathActivation (e : Env) (a : Args) :=
  readLog e 86 (a.block+8) :: quiet e 87 :: readLog e 88 (a.config+1016) :: quiet e 89 :: quiet e 90 ::
    (if epoch a < a.activation then pathBad e else pathOverride0 e a)

def pathPrior0 (e : Env) (a : Args) :=
  readLog e 80 (a.parent+64) :: readLog e 81 (a.config+952) :: quiet e 82 :: quiet e 83 ::
    (if a.earlier.w0 < a.threshold.w0 then pathOk e else pathBad e)

def pathPrior1 (e : Env) (a : Args) :=
  readLog e 75 (a.parent+72) :: readLog e 76 (a.config+960) :: quiet e 77 :: quiet e 78 ::
    (if a.earlier.w1 < a.threshold.w1 then pathOk e else quiet e 79 :: (if a.threshold.w1 < a.earlier.w1 then pathBad e else pathPrior0 e a))

def pathPrior2 (e : Env) (a : Args) :=
  readLog e 70 (a.parent+80) :: readLog e 71 (a.config+968) :: quiet e 72 :: quiet e 73 ::
    (if a.earlier.w2 < a.threshold.w2 then pathOk e else quiet e 74 :: (if a.threshold.w2 < a.earlier.w2 then pathBad e else pathPrior1 e a))

def pathPrior3 (e : Env) (a : Args) :=
  readLog e 65 (a.parent+88) :: readLog e 66 (a.config+976) :: quiet e 67 :: quiet e 68 ::
    (if a.earlier.w3 < a.threshold.w3 then pathOk e else quiet e 69 :: (if a.threshold.w3 < a.earlier.w3 then pathBad e else pathPrior2 e a))

def pathReached0 (e : Env) (a : Args) :=
  readLog e 61 (a.terminal+64) :: readLog e 62 (a.config+952) :: quiet e 63 :: quiet e 64 ::
    (if a.total.w0 < a.threshold.w0 then pathBad e else pathPrior3 e a)

def pathReached1 (e : Env) (a : Args) :=
  readLog e 56 (a.terminal+72) :: readLog e 57 (a.config+960) :: quiet e 58 :: quiet e 59 ::
    (if a.total.w1 < a.threshold.w1 then pathBad e else quiet e 60 :: (if a.threshold.w1 < a.total.w1 then pathPrior3 e a else pathReached0 e a))

def pathReached2 (e : Env) (a : Args) :=
  readLog e 51 (a.terminal+80) :: readLog e 52 (a.config+968) :: quiet e 53 :: quiet e 54 ::
    (if a.total.w2 < a.threshold.w2 then pathBad e else quiet e 55 :: (if a.threshold.w2 < a.total.w2 then pathPrior3 e a else pathReached1 e a))

def pathReached3 (e : Env) (a : Args) :=
  readLog e 46 (a.terminal+88) :: readLog e 47 (a.config+976) :: quiet e 48 :: quiet e 49 ::
    (if a.total.w3 < a.threshold.w3 then pathBad e else quiet e 50 :: (if a.threshold.w3 < a.total.w3 then pathPrior3 e a else pathReached2 e a))

def pathSecond3 (e : Env) (a : Args) :=
  readLog e 42 (a.terminal+56) :: readLog e 43 (a.parent+24) :: quiet e 44 :: quiet e 45 ::
    (if a.linkHash.w3 ≠ a.priorHash.w3 then pathBad e else pathReached3 e a)

def pathSecond2 (e : Env) (a : Args) :=
  readLog e 38 (a.terminal+48) :: readLog e 39 (a.parent+16) :: quiet e 40 :: quiet e 41 ::
    (if a.linkHash.w2 ≠ a.priorHash.w2 then pathBad e else pathSecond3 e a)

def pathSecond1 (e : Env) (a : Args) :=
  readLog e 34 (a.terminal+40) :: readLog e 35 (a.parent+8) :: quiet e 36 :: quiet e 37 ::
    (if a.linkHash.w1 ≠ a.priorHash.w1 then pathBad e else pathSecond2 e a)

def pathSecond0 (e : Env) (a : Args) :=
  readLog e 30 (a.terminal+32) :: readLog e 31 a.parent :: quiet e 32 :: quiet e 33 ::
    (if a.linkHash.w0 ≠ a.priorHash.w0 then pathBad e else pathSecond1 e a)

def pathFirst3 (e : Env) (a : Args) :=
  readLog e 26 ((payload a)+32) :: readLog e 27 (a.terminal+24) :: quiet e 28 :: quiet e 29 ::
    (if a.payloadHash.w3 ≠ a.terminalHash.w3 then pathBad e else pathSecond0 e a)

def pathFirst2 (e : Env) (a : Args) :=
  readLog e 22 ((payload a)+24) :: readLog e 23 (a.terminal+16) :: quiet e 24 :: quiet e 25 ::
    (if a.payloadHash.w2 ≠ a.terminalHash.w2 then pathBad e else pathFirst3 e a)

def pathFirst1 (e : Env) (a : Args) :=
  readLog e 18 ((payload a)+16) :: readLog e 19 (a.terminal+8) :: quiet e 20 :: quiet e 21 ::
    (if a.payloadHash.w1 ≠ a.terminalHash.w1 then pathBad e else pathFirst2 e a)

def pathFirst0 (e : Env) (a : Args) :=
  readLog e 14 ((payload a)+8) :: readLog e 15 a.terminal :: quiet e 16 :: quiet e 17 ::
    (if a.payloadHash.w0 ≠ a.terminalHash.w0 then pathBad e else pathFirst1 e a)

def pathParentPresent (e : Env) (a : Args) :=
  quiet e 13 ::
    (if a.parent = 0 then pathBad e else pathFirst0 e a)

def pathBlockPresent (e : Env) (a : Args) :=
  quiet e 12 ::
    (if a.terminal = 0 then pathBad e else pathParentPresent e a)

def pathHash3 (e : Env) (a : Args) :=
  readLog e 10 (a.config+1008) :: quiet e 11 ::
    (if a.overrideHash.w3 ≠ 0 then pathActivation e a else pathBlockPresent e a)

def pathHash2 (e : Env) (a : Args) :=
  readLog e 8 (a.config+1000) :: quiet e 9 ::
    (if a.overrideHash.w2 ≠ 0 then pathActivation e a else pathHash3 e a)

def pathHash1 (e : Env) (a : Args) :=
  readLog e 6 (a.config+992) :: quiet e 7 ::
    (if a.overrideHash.w1 ≠ 0 then pathActivation e a else pathHash2 e a)

def pathHash0 (e : Env) (a : Args) :=
  readLog e 4 (a.config+984) :: quiet e 5 ::
    (if a.overrideHash.w0 ≠ 0 then pathActivation e a else pathHash1 e a)

def pathStart (e : Env) (a : Args) :=
  readLog e 0 (a.block+88) :: quiet e 1 :: readLog e 2 (body a + payloadField a.preset) :: quiet e 3 ::
    pathHash0 e a

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) := pathStart e a

private theorem safeBad (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) : Safe e a (pathBad e) 2 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  exact ((nil.skip 85).skip 84)

private theorem safeOk (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m a) : Safe e a (pathOk e) 2 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  exact ((nil.skip 108).skip 107)

private theorem safeOverride3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride3 e a) 6 := by
  have rest : Safe e a (if a.payloadHash.w3 ≠ a.overrideHash.w3 then pathBad e else pathOk e) 2 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOk e he).raise (by decide)
  exact ((((rest.skip 106).skip 105).io 104 false (a.config+1008) 8 (readOverrideHash3 he).permit).io 103 false ((payload a)+32) 8 (readPayloadHash3 he).permit)

private theorem safeOverride2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride2 e a) 10 := by
  have rest : Safe e a (if a.payloadHash.w2 ≠ a.overrideHash.w2 then pathBad e else pathOverride3 e a) 6 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride3 e he).raise (by decide)
  exact ((((rest.skip 102).skip 101).io 100 false (a.config+1000) 8 (readOverrideHash2 he).permit).io 99 false ((payload a)+24) 8 (readPayloadHash2 he).permit)

private theorem safeOverride1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride1 e a) 14 := by
  have rest : Safe e a (if a.payloadHash.w1 ≠ a.overrideHash.w1 then pathBad e else pathOverride2 e a) 10 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride2 e he).raise (by decide)
  exact ((((rest.skip 98).skip 97).io 96 false (a.config+992) 8 (readOverrideHash1 he).permit).io 95 false ((payload a)+16) 8 (readPayloadHash1 he).permit)

private theorem safeOverride0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathOverride0 e a) 18 := by
  have rest : Safe e a (if a.payloadHash.w0 ≠ a.overrideHash.w0 then pathBad e else pathOverride1 e a) 14 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride1 e he).raise (by decide)
  exact ((((rest.skip 94).skip 93).io 92 false (a.config+984) 8 (readOverrideHash0 he).permit).io 91 false ((payload a)+8) 8 (readPayloadHash0 he).permit)

private theorem safeActivation (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathActivation e a) 23 := by
  have rest : Safe e a (if epoch a < a.activation then pathBad e else pathOverride0 e a) 18 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeOverride0 e he).raise (by decide)
  exact (((((rest.skip 90).skip 89).io 88 false (a.config+1016) 8 (readActivation he).permit).skip 87).io 86 false (a.block+8) 8 (readSlot he).permit)

private theorem safePrior0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (_ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior0 e a) 6 := by
  have rest : Safe e a (if a.earlier.w0 < a.threshold.w0 then pathOk e else pathBad e) 2 := by
    split
    · exact (safeOk e he).raise (by decide)
    · exact (safeBad e he).raise (by decide)
  exact ((((rest.skip 83).skip 82).io 81 false (a.config+952) 8 (readThreshold0 he).permit).io 80 false (a.parent+64) 8 (readEarlier0 he hp).permit)

private theorem safePrior1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior1 e a) 11 := by
  have rest : Safe e a (if a.earlier.w1 < a.threshold.w1 then pathOk e else quiet e 79 :: (if a.threshold.w1 < a.earlier.w1 then pathBad e else pathPrior0 e a)) 7 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.skip (fuel := 6) ?_ _
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior0 e he ht hp).raise (by decide)
  exact ((((rest.skip 78).skip 77).io 76 false (a.config+960) 8 (readThreshold1 he).permit).io 75 false (a.parent+72) 8 (readEarlier1 he hp).permit)

private theorem safePrior2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior2 e a) 16 := by
  have rest : Safe e a (if a.earlier.w2 < a.threshold.w2 then pathOk e else quiet e 74 :: (if a.threshold.w2 < a.earlier.w2 then pathBad e else pathPrior1 e a)) 12 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.skip (fuel := 11) ?_ _
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior1 e he ht hp).raise (by decide)
  exact ((((rest.skip 73).skip 72).io 71 false (a.config+968) 8 (readThreshold2 he).permit).io 70 false (a.parent+80) 8 (readEarlier2 he hp).permit)

private theorem safePrior3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathPrior3 e a) 21 := by
  have rest : Safe e a (if a.earlier.w3 < a.threshold.w3 then pathOk e else quiet e 69 :: (if a.threshold.w3 < a.earlier.w3 then pathBad e else pathPrior2 e a)) 17 := by
    split
    · exact (safeOk e he).raise (by decide)
    · refine Safe.skip (fuel := 16) ?_ _
      split
      · exact (safeBad e he).raise (by decide)
      · exact (safePrior2 e he ht hp).raise (by decide)
  exact ((((rest.skip 68).skip 67).io 66 false (a.config+976) 8 (readThreshold3 he).permit).io 65 false (a.parent+88) 8 (readEarlier3 he hp).permit)

private theorem safeReached0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached0 e a) 25 := by
  have rest : Safe e a (if a.total.w0 < a.threshold.w0 then pathBad e else pathPrior3 e a) 21 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safePrior3 e he ht hp).raise (by decide)
  exact ((((rest.skip 64).skip 63).io 62 false (a.config+952) 8 (readThreshold0 he).permit).io 61 false (a.terminal+64) 8 (readTotal0 he ht).permit)

private theorem safeReached1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached1 e a) 30 := by
  have rest : Safe e a (if a.total.w1 < a.threshold.w1 then pathBad e else quiet e 60 :: (if a.threshold.w1 < a.total.w1 then pathPrior3 e a else pathReached0 e a)) 26 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.skip (fuel := 25) ?_ _
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached0 e he ht hp).raise (by decide)
  exact ((((rest.skip 59).skip 58).io 57 false (a.config+960) 8 (readThreshold1 he).permit).io 56 false (a.terminal+72) 8 (readTotal1 he ht).permit)

private theorem safeReached2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached2 e a) 35 := by
  have rest : Safe e a (if a.total.w2 < a.threshold.w2 then pathBad e else quiet e 55 :: (if a.threshold.w2 < a.total.w2 then pathPrior3 e a else pathReached1 e a)) 31 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.skip (fuel := 30) ?_ _
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached1 e he ht hp).raise (by decide)
  exact ((((rest.skip 54).skip 53).io 52 false (a.config+968) 8 (readThreshold2 he).permit).io 51 false (a.terminal+80) 8 (readTotal2 he ht).permit)

private theorem safeReached3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathReached3 e a) 40 := by
  have rest : Safe e a (if a.total.w3 < a.threshold.w3 then pathBad e else quiet e 50 :: (if a.threshold.w3 < a.total.w3 then pathPrior3 e a else pathReached2 e a)) 36 := by
    split
    · exact (safeBad e he).raise (by decide)
    · refine Safe.skip (fuel := 35) ?_ _
      split
      · exact (safePrior3 e he ht hp).raise (by decide)
      · exact (safeReached2 e he ht hp).raise (by decide)
  exact ((((rest.skip 49).skip 48).io 47 false (a.config+976) 8 (readThreshold3 he).permit).io 46 false (a.terminal+88) 8 (readTotal3 he ht).permit)

private theorem safeSecond3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond3 e a) 44 := by
  have rest : Safe e a (if a.linkHash.w3 ≠ a.priorHash.w3 then pathBad e else pathReached3 e a) 40 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeReached3 e he ht hp).raise (by decide)
  exact ((((rest.skip 45).skip 44).io 43 false (a.parent+24) 8 (readPriorHash3 he hp).permit).io 42 false (a.terminal+56) 8 (readLinkHash3 he ht).permit)

private theorem safeSecond2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond2 e a) 48 := by
  have rest : Safe e a (if a.linkHash.w2 ≠ a.priorHash.w2 then pathBad e else pathSecond3 e a) 44 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond3 e he ht hp).raise (by decide)
  exact ((((rest.skip 41).skip 40).io 39 false (a.parent+16) 8 (readPriorHash2 he hp).permit).io 38 false (a.terminal+48) 8 (readLinkHash2 he ht).permit)

private theorem safeSecond1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond1 e a) 52 := by
  have rest : Safe e a (if a.linkHash.w1 ≠ a.priorHash.w1 then pathBad e else pathSecond2 e a) 48 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond2 e he ht hp).raise (by decide)
  exact ((((rest.skip 37).skip 36).io 35 false (a.parent+8) 8 (readPriorHash1 he hp).permit).io 34 false (a.terminal+40) 8 (readLinkHash1 he ht).permit)

private theorem safeSecond0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathSecond0 e a) 56 := by
  have rest : Safe e a (if a.linkHash.w0 ≠ a.priorHash.w0 then pathBad e else pathSecond1 e a) 52 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond1 e he ht hp).raise (by decide)
  exact ((((rest.skip 33).skip 32).io 31 false a.parent 8 (readPriorHash0 he hp).permit).io 30 false (a.terminal+32) 8 (readLinkHash0 he ht).permit)

private theorem safeFirst3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst3 e a) 60 := by
  have rest : Safe e a (if a.payloadHash.w3 ≠ a.terminalHash.w3 then pathBad e else pathSecond0 e a) 56 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeSecond0 e he ht hp).raise (by decide)
  exact ((((rest.skip 29).skip 28).io 27 false (a.terminal+24) 8 (readTerminalHash3 he ht).permit).io 26 false ((payload a)+32) 8 (readPayloadHash3 he).permit)

private theorem safeFirst2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst2 e a) 64 := by
  have rest : Safe e a (if a.payloadHash.w2 ≠ a.terminalHash.w2 then pathBad e else pathFirst3 e a) 60 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst3 e he ht hp).raise (by decide)
  exact ((((rest.skip 25).skip 24).io 23 false (a.terminal+16) 8 (readTerminalHash2 he ht).permit).io 22 false ((payload a)+24) 8 (readPayloadHash2 he).permit)

private theorem safeFirst1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst1 e a) 68 := by
  have rest : Safe e a (if a.payloadHash.w1 ≠ a.terminalHash.w1 then pathBad e else pathFirst2 e a) 64 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst2 e he ht hp).raise (by decide)
  exact ((((rest.skip 21).skip 20).io 19 false (a.terminal+8) 8 (readTerminalHash1 he ht).permit).io 18 false ((payload a)+16) 8 (readPayloadHash1 he).permit)

private theorem safeFirst0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0) : Safe e a (pathFirst0 e a) 72 := by
  have rest : Safe e a (if a.payloadHash.w0 ≠ a.terminalHash.w0 then pathBad e else pathFirst1 e a) 68 := by
    split
    · exact (safeBad e he).raise (by decide)
    · exact (safeFirst1 e he ht hp).raise (by decide)
  exact ((((rest.skip 17).skip 16).io 15 false a.terminal 8 (readTerminalHash0 he ht).permit).io 14 false ((payload a)+8) 8 (readPayloadHash0 he).permit)

private theorem safeParentPresent (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ht : a.terminal ≠ 0) : Safe e a (pathParentPresent e a) 73 := by
  have rest : Safe e a (if a.parent = 0 then pathBad e else pathFirst0 e a) 72 := by
    split
    · exact (safeBad e he).raise (by decide)
    · rename_i hp; exact (safeFirst0 e he ht hp).raise (by decide)
  exact (rest.skip 13)

private theorem safeBlockPresent (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathBlockPresent e a) 74 := by
  have rest : Safe e a (if a.terminal = 0 then pathBad e else pathParentPresent e a) 73 := by
    split
    · exact (safeBad e he).raise (by decide)
    · rename_i ht; exact (safeParentPresent e he ht).raise (by decide)
  exact (rest.skip 12)

private theorem safeHash3 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash3 e a) 76 := by
  have rest : Safe e a (if a.overrideHash.w3 ≠ 0 then pathActivation e a else pathBlockPresent e a) 74 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeBlockPresent e he).raise (by decide)
  exact ((rest.skip 11).io 10 false (a.config+1008) 8 (readOverrideHash3 he).permit)

private theorem safeHash2 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash2 e a) 78 := by
  have rest : Safe e a (if a.overrideHash.w2 ≠ 0 then pathActivation e a else pathHash3 e a) 76 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash3 e he).raise (by decide)
  exact ((rest.skip 9).io 8 false (a.config+1000) 8 (readOverrideHash2 he).permit)

private theorem safeHash1 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash1 e a) 80 := by
  have rest : Safe e a (if a.overrideHash.w1 ≠ 0 then pathActivation e a else pathHash2 e a) 78 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash2 e he).raise (by decide)
  exact ((rest.skip 7).io 6 false (a.config+992) 8 (readOverrideHash1 he).permit)

private theorem safeHash0 (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathHash0 e a) 82 := by
  have rest : Safe e a (if a.overrideHash.w0 ≠ 0 then pathActivation e a else pathHash1 e a) 80 := by
    split
    · exact (safeActivation e he).raise (by decide)
    · exact (safeHash1 e he).raise (by decide)
  exact ((rest.skip 5).io 4 false (a.config+984) 8 (readOverrideHash0 he).permit)

private theorem safeStart (e : Env) {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) : Safe e a (pathStart e a) 86 := by
  exact (((((safeHash0 e he).skip 3).io 2 false (body a + payloadField a.preset) 8 (readPayloadOff he).permit).skip 1).io 0 false (a.block+88) 8 (readBodyOff he).permit)

theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := safeStart e he

private theorem stageOverride3 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s103 : State) (H103 : Ready e a 103 s103) (mem : s103.mem.read8 = m)
    (_v0 : get s103 0 = addr a.block)
    (_v1 : get s103 1 = addr a.terminal)
    (_v2 : get s103 2 = addr a.parent)
    (v3 : get s103 3 = addr a.config)
    (v4 : get s103 4 = addr (payload a))
    (ok : Post m a (resultOverride3 a) m) : Runs e m a s103 (pathOverride3 e a) := by
  unfold pathOverride3
  unfold resultOverride3 at ok
  let s104 := (put s103 5 (addr (u64At s103.mem.read8 ((payload a)+32)))).advancePC
  obtain ⟨step103,H104⟩ := readStep ha (s := s103) H103 5 4 32 ((payload a)+32) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s103 4 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (readPayloadHash3 he).permit
  have val104 : get s104 5 = addr a.payloadHash.w3 := by
    rw [show get s104 5 = addr (u64At s103.mem.read8 ((payload a)+32)) from rfl,
      show s103.mem.read8 = m from mem,(readPayloadHash3 he).value]
  let s105 := (put s104 6 (addr (u64At s104.mem.read8 (a.config+1008)))).advancePC
  obtain ⟨step104,H105⟩ := readStep ha (s := s104) H104 6 3 1008 (a.config+1008) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s104 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readOverrideHash3 he).permit
  have val105 : get s105 6 = addr a.overrideHash.w3 := by
    rw [show get s105 6 = addr (u64At s104.mem.read8 (a.config+1008)) from rfl,
      show s104.mem.read8 = m from mem,(readOverrideHash3 he).value]
  let s106 := (s105.setPState (AddWithCarry64 (get s105 5) (~~~(get s105 6)) true).2).advancePC
  have H106 := H105.flags (AddWithCarry64 (get s105 5) (~~~(get s105 6)) true).2
  have step105 : Fragment e s105 s106 (quiet e 105) :=
    single ha.1 H105.mem.loaded H105.running H105.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H105.pc,H105.sp,rfl,rfl⟩)
  have cond106 : ConditionHolds .NE s106.pstate = decide (a.payloadHash.w3 ≠ a.overrideHash.w3) := by
    change ConditionHolds _ (AddWithCarry64 (get s105 5) (~~~(get s105 6)) true).2 = _
    rw [(show get s105 5 = addr a.payloadHash.w3 from val104),(show get s105 6 = addr a.overrideHash.w3 from val105)]
    exact compareNE (readPayloadHash3 he).bound (readOverrideHash3 he).bound
  have step106 := single ha.1 H106.mem.loaded H106.running H106.pc (by unfold lengthOf;decide)
    (.bCond .NE (-88)) rfl rfl rfl (condBranch e.prog s106 _ (-88) _ cond106) (Event.mk.injEq .. |>.mpr ⟨H106.pc,H106.sp,rfl,rfl⟩)
  refine thenRun step103 (thenRun step104 (thenRun step105 (thenRun step106 (?_))))
  by_cases no106 : a.payloadHash.w3 ≠ a.overrideHash.w3
  · rw [ite_eq_left no106] at ok
    rw [ite_eq_left no106,decide_eq_true no106]
    exact finishBad ha _ (H106.jump (-88) rfl) (show Post m a 47 s103.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no106] at ok
  rw [ite_eq_right no106,decide_eq_false no106]
  exact finishOk ha _ H106.follow (show Post m a 0 s103.mem.read8 by rw [mem];exact ok)

private theorem stageOverride2 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s99 : State) (H99 : Ready e a 99 s99) (mem : s99.mem.read8 = m)
    (v0 : get s99 0 = addr a.block)
    (v1 : get s99 1 = addr a.terminal)
    (v2 : get s99 2 = addr a.parent)
    (v3 : get s99 3 = addr a.config)
    (v4 : get s99 4 = addr (payload a))
    (ok : Post m a (resultOverride2 a) m) : Runs e m a s99 (pathOverride2 e a) := by
  unfold pathOverride2
  unfold resultOverride2 at ok
  let s100 := (put s99 5 (addr (u64At s99.mem.read8 ((payload a)+24)))).advancePC
  obtain ⟨step99,H100⟩ := readStep ha (s := s99) H99 5 4 24 ((payload a)+24) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s99 4 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (readPayloadHash2 he).permit
  have val100 : get s100 5 = addr a.payloadHash.w2 := by
    rw [show get s100 5 = addr (u64At s99.mem.read8 ((payload a)+24)) from rfl,
      show s99.mem.read8 = m from mem,(readPayloadHash2 he).value]
  let s101 := (put s100 6 (addr (u64At s100.mem.read8 (a.config+1000)))).advancePC
  obtain ⟨step100,H101⟩ := readStep ha (s := s100) H100 6 3 1000 (a.config+1000) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s100 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readOverrideHash2 he).permit
  have val101 : get s101 6 = addr a.overrideHash.w2 := by
    rw [show get s101 6 = addr (u64At s100.mem.read8 (a.config+1000)) from rfl,
      show s100.mem.read8 = m from mem,(readOverrideHash2 he).value]
  let s102 := (s101.setPState (AddWithCarry64 (get s101 5) (~~~(get s101 6)) true).2).advancePC
  have H102 := H101.flags (AddWithCarry64 (get s101 5) (~~~(get s101 6)) true).2
  have step101 : Fragment e s101 s102 (quiet e 101) :=
    single ha.1 H101.mem.loaded H101.running H101.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H101.pc,H101.sp,rfl,rfl⟩)
  have cond102 : ConditionHolds .NE s102.pstate = decide (a.payloadHash.w2 ≠ a.overrideHash.w2) := by
    change ConditionHolds _ (AddWithCarry64 (get s101 5) (~~~(get s101 6)) true).2 = _
    rw [(show get s101 5 = addr a.payloadHash.w2 from val100),(show get s101 6 = addr a.overrideHash.w2 from val101)]
    exact compareNE (readPayloadHash2 he).bound (readOverrideHash2 he).bound
  have step102 := single ha.1 H102.mem.loaded H102.running H102.pc (by unfold lengthOf;decide)
    (.bCond .NE (-72)) rfl rfl rfl (condBranch e.prog s102 _ (-72) _ cond102) (Event.mk.injEq .. |>.mpr ⟨H102.pc,H102.sp,rfl,rfl⟩)
  refine thenRun step99 (thenRun step100 (thenRun step101 (thenRun step102 (?_))))
  by_cases no102 : a.payloadHash.w2 ≠ a.overrideHash.w2
  · rw [ite_eq_left no102] at ok
    rw [ite_eq_left no102,decide_eq_true no102]
    exact finishBad ha _ (H102.jump (-72) rfl) (show Post m a 47 s99.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no102] at ok
  rw [ite_eq_right no102,decide_eq_false no102]
  exact stageOverride3 ha he _ H102.follow mem v0 v1 v2 v3 v4 ok

private theorem stageOverride1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s95 : State) (H95 : Ready e a 95 s95) (mem : s95.mem.read8 = m)
    (v0 : get s95 0 = addr a.block)
    (v1 : get s95 1 = addr a.terminal)
    (v2 : get s95 2 = addr a.parent)
    (v3 : get s95 3 = addr a.config)
    (v4 : get s95 4 = addr (payload a))
    (ok : Post m a (resultOverride1 a) m) : Runs e m a s95 (pathOverride1 e a) := by
  unfold pathOverride1
  unfold resultOverride1 at ok
  let s96 := (put s95 5 (addr (u64At s95.mem.read8 ((payload a)+16)))).advancePC
  obtain ⟨step95,H96⟩ := readStep ha (s := s95) H95 5 4 16 ((payload a)+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s95 4 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (readPayloadHash1 he).permit
  have val96 : get s96 5 = addr a.payloadHash.w1 := by
    rw [show get s96 5 = addr (u64At s95.mem.read8 ((payload a)+16)) from rfl,
      show s95.mem.read8 = m from mem,(readPayloadHash1 he).value]
  let s97 := (put s96 6 (addr (u64At s96.mem.read8 (a.config+992)))).advancePC
  obtain ⟨step96,H97⟩ := readStep ha (s := s96) H96 6 3 992 (a.config+992) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s96 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readOverrideHash1 he).permit
  have val97 : get s97 6 = addr a.overrideHash.w1 := by
    rw [show get s97 6 = addr (u64At s96.mem.read8 (a.config+992)) from rfl,
      show s96.mem.read8 = m from mem,(readOverrideHash1 he).value]
  let s98 := (s97.setPState (AddWithCarry64 (get s97 5) (~~~(get s97 6)) true).2).advancePC
  have H98 := H97.flags (AddWithCarry64 (get s97 5) (~~~(get s97 6)) true).2
  have step97 : Fragment e s97 s98 (quiet e 97) :=
    single ha.1 H97.mem.loaded H97.running H97.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H97.pc,H97.sp,rfl,rfl⟩)
  have cond98 : ConditionHolds .NE s98.pstate = decide (a.payloadHash.w1 ≠ a.overrideHash.w1) := by
    change ConditionHolds _ (AddWithCarry64 (get s97 5) (~~~(get s97 6)) true).2 = _
    rw [(show get s97 5 = addr a.payloadHash.w1 from val96),(show get s97 6 = addr a.overrideHash.w1 from val97)]
    exact compareNE (readPayloadHash1 he).bound (readOverrideHash1 he).bound
  have step98 := single ha.1 H98.mem.loaded H98.running H98.pc (by unfold lengthOf;decide)
    (.bCond .NE (-56)) rfl rfl rfl (condBranch e.prog s98 _ (-56) _ cond98) (Event.mk.injEq .. |>.mpr ⟨H98.pc,H98.sp,rfl,rfl⟩)
  refine thenRun step95 (thenRun step96 (thenRun step97 (thenRun step98 (?_))))
  by_cases no98 : a.payloadHash.w1 ≠ a.overrideHash.w1
  · rw [ite_eq_left no98] at ok
    rw [ite_eq_left no98,decide_eq_true no98]
    exact finishBad ha _ (H98.jump (-56) rfl) (show Post m a 47 s95.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no98] at ok
  rw [ite_eq_right no98,decide_eq_false no98]
  exact stageOverride2 ha he _ H98.follow mem v0 v1 v2 v3 v4 ok

private theorem stageOverride0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s91 : State) (H91 : Ready e a 91 s91) (mem : s91.mem.read8 = m)
    (v0 : get s91 0 = addr a.block)
    (v1 : get s91 1 = addr a.terminal)
    (v2 : get s91 2 = addr a.parent)
    (v3 : get s91 3 = addr a.config)
    (v4 : get s91 4 = addr (payload a))
    (ok : Post m a (resultOverride0 a) m) : Runs e m a s91 (pathOverride0 e a) := by
  unfold pathOverride0
  unfold resultOverride0 at ok
  let s92 := (put s91 5 (addr (u64At s91.mem.read8 ((payload a)+8)))).advancePC
  obtain ⟨step91,H92⟩ := readStep ha (s := s91) H91 5 4 8 ((payload a)+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s91 4 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (readPayloadHash0 he).permit
  have val92 : get s92 5 = addr a.payloadHash.w0 := by
    rw [show get s92 5 = addr (u64At s91.mem.read8 ((payload a)+8)) from rfl,
      show s91.mem.read8 = m from mem,(readPayloadHash0 he).value]
  let s93 := (put s92 6 (addr (u64At s92.mem.read8 (a.config+984)))).advancePC
  obtain ⟨step92,H93⟩ := readStep ha (s := s92) H92 6 3 984 (a.config+984) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s92 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readOverrideHash0 he).permit
  have val93 : get s93 6 = addr a.overrideHash.w0 := by
    rw [show get s93 6 = addr (u64At s92.mem.read8 (a.config+984)) from rfl,
      show s92.mem.read8 = m from mem,(readOverrideHash0 he).value]
  let s94 := (s93.setPState (AddWithCarry64 (get s93 5) (~~~(get s93 6)) true).2).advancePC
  have H94 := H93.flags (AddWithCarry64 (get s93 5) (~~~(get s93 6)) true).2
  have step93 : Fragment e s93 s94 (quiet e 93) :=
    single ha.1 H93.mem.loaded H93.running H93.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H93.pc,H93.sp,rfl,rfl⟩)
  have cond94 : ConditionHolds .NE s94.pstate = decide (a.payloadHash.w0 ≠ a.overrideHash.w0) := by
    change ConditionHolds _ (AddWithCarry64 (get s93 5) (~~~(get s93 6)) true).2 = _
    rw [(show get s93 5 = addr a.payloadHash.w0 from val92),(show get s93 6 = addr a.overrideHash.w0 from val93)]
    exact compareNE (readPayloadHash0 he).bound (readOverrideHash0 he).bound
  have step94 := single ha.1 H94.mem.loaded H94.running H94.pc (by unfold lengthOf;decide)
    (.bCond .NE (-40)) rfl rfl rfl (condBranch e.prog s94 _ (-40) _ cond94) (Event.mk.injEq .. |>.mpr ⟨H94.pc,H94.sp,rfl,rfl⟩)
  refine thenRun step91 (thenRun step92 (thenRun step93 (thenRun step94 (?_))))
  by_cases no94 : a.payloadHash.w0 ≠ a.overrideHash.w0
  · rw [ite_eq_left no94] at ok
    rw [ite_eq_left no94,decide_eq_true no94]
    exact finishBad ha _ (H94.jump (-40) rfl) (show Post m a 47 s91.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no94] at ok
  rw [ite_eq_right no94,decide_eq_false no94]
  exact stageOverride1 ha he _ H94.follow mem v0 v1 v2 v3 v4 ok

private theorem stageActivation {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s86 : State) (H86 : Ready e a 86 s86) (mem : s86.mem.read8 = m)
    (v0 : get s86 0 = addr a.block)
    (v1 : get s86 1 = addr a.terminal)
    (v2 : get s86 2 = addr a.parent)
    (v3 : get s86 3 = addr a.config)
    (v4 : get s86 4 = addr (payload a))
    (ok : Post m a (resultActivation a) m) : Runs e m a s86 (pathActivation e a) := by
  unfold pathActivation
  unfold resultActivation at ok
  let s87 := (put s86 5 (addr (u64At s86.mem.read8 (a.block+8)))).advancePC
  obtain ⟨step86,H87⟩ := readStep ha (s := s86) H86 5 0 8 (a.block+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s86 0 = addr a.block from v0),← BitVec.ofNat_add] <;> rfl)
    (readSlot he).permit
  have val87 : get s87 5 = addr a.slot := by
    rw [show get s87 5 = addr (u64At s86.mem.read8 (a.block+8)) from rfl,
      show s86.mem.read8 = m from mem,(readSlot he).value]
  let s88 := (put s87 5 (addr (epoch a))).advancePC
  have step87 : Fragment e s87 s88 (quiet e 87) :=
    single ha.1 H87.mem.loaded H87.running H87.pc (by unfold lengthOf;decide)
    (lsr 5 5 (ComputeEpochAtSlot.log2SlotsPerEpoch (shape a))) rfl rfl rfl (by
      rw [lantern_seen_size.lsrStep _ _ _ _ _ (by cases shape a <;> decide)]
      change (put s87 5 (get s87 5 >>> ComputeEpochAtSlot.log2SlotsPerEpoch a.preset)).advancePC = _
      rw [(show get s87 5 = addr a.slot from val87),epochShift he]) (Event.mk.injEq .. |>.mpr ⟨H87.pc,H87.sp,rfl,rfl⟩)
  have H88 : Ready e a 88 s88 := H87.setReg 5 (addr (epoch a)) (by decide)
  let s89 := (put s88 6 (addr (u64At s88.mem.read8 (a.config+1016)))).advancePC
  obtain ⟨step88,H89⟩ := readStep ha (s := s88) H88 6 3 1016 (a.config+1016) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s88 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readActivation he).permit
  have val89 : get s89 6 = addr a.activation := by
    rw [show get s89 6 = addr (u64At s88.mem.read8 (a.config+1016)) from rfl,
      show s88.mem.read8 = m from mem,(readActivation he).value]
  let s90 := (s89.setPState (AddWithCarry64 (get s89 5) (~~~(get s89 6)) true).2).advancePC
  have H90 := H89.flags (AddWithCarry64 (get s89 5) (~~~(get s89 6)) true).2
  have step89 : Fragment e s89 s90 (quiet e 89) :=
    single ha.1 H89.mem.loaded H89.running H89.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H89.pc,H89.sp,rfl,rfl⟩)
  have cond90 : ConditionHolds .CC s90.pstate = decide (epoch a < a.activation) := by
    change ConditionHolds _ (AddWithCarry64 (get s89 5) (~~~(get s89 6)) true).2 = _
    rw [(show get s89 5 = addr (epoch a) from rfl),(show get s89 6 = addr a.activation from val89)]
    exact compareLT (epochBound he) (readActivation he).bound
  have step90 := single ha.1 H90.mem.loaded H90.running H90.pc (by unfold lengthOf;decide)
    (.bCond .CC (-24)) rfl rfl rfl (condBranch e.prog s90 _ (-24) _ cond90) (Event.mk.injEq .. |>.mpr ⟨H90.pc,H90.sp,rfl,rfl⟩)
  refine thenRun step86 (thenRun step87 (thenRun step88 (thenRun step89 (thenRun step90 (?_)))))
  by_cases no90 : epoch a < a.activation
  · rw [ite_eq_left no90] at ok
    rw [ite_eq_left no90,decide_eq_true no90]
    exact finishBad ha _ (H90.jump (-24) rfl) (show Post m a 47 s86.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no90] at ok
  rw [ite_eq_right no90,decide_eq_false no90]
  exact stageOverride0 ha he _ H90.follow mem v0 v1 v2 v3 v4 ok

private theorem stagePrior0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (_ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s80 : State) (H80 : Ready e a 80 s80) (mem : s80.mem.read8 = m)
    (_v0 : get s80 0 = addr a.block)
    (_v1 : get s80 1 = addr a.terminal)
    (v2 : get s80 2 = addr a.parent)
    (v3 : get s80 3 = addr a.config)
    (_v4 : get s80 4 = addr (payload a))
    (ok : Post m a (resultPrior0 a) m) : Runs e m a s80 (pathPrior0 e a) := by
  unfold pathPrior0
  unfold resultPrior0 at ok
  let s81 := (put s80 5 (addr (u64At s80.mem.read8 (a.parent+64)))).advancePC
  obtain ⟨step80,H81⟩ := readStep ha (s := s80) H80 5 2 64 (a.parent+64) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s80 2 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (readEarlier0 he hp).permit
  have val81 : get s81 5 = addr a.earlier.w0 := by
    rw [show get s81 5 = addr (u64At s80.mem.read8 (a.parent+64)) from rfl,
      show s80.mem.read8 = m from mem,(readEarlier0 he hp).value]
  let s82 := (put s81 6 (addr (u64At s81.mem.read8 (a.config+952)))).advancePC
  obtain ⟨step81,H82⟩ := readStep ha (s := s81) H81 6 3 952 (a.config+952) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s81 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readThreshold0 he).permit
  have val82 : get s82 6 = addr a.threshold.w0 := by
    rw [show get s82 6 = addr (u64At s81.mem.read8 (a.config+952)) from rfl,
      show s81.mem.read8 = m from mem,(readThreshold0 he).value]
  let s83 := (s82.setPState (AddWithCarry64 (get s82 5) (~~~(get s82 6)) true).2).advancePC
  have H83 := H82.flags (AddWithCarry64 (get s82 5) (~~~(get s82 6)) true).2
  have step82 : Fragment e s82 s83 (quiet e 82) :=
    single ha.1 H82.mem.loaded H82.running H82.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H82.pc,H82.sp,rfl,rfl⟩)
  have cond83 : ConditionHolds .CC s83.pstate = decide (a.earlier.w0 < a.threshold.w0) := by
    change ConditionHolds _ (AddWithCarry64 (get s82 5) (~~~(get s82 6)) true).2 = _
    rw [(show get s82 5 = addr a.earlier.w0 from val81),(show get s82 6 = addr a.threshold.w0 from val82)]
    exact compareLT (readEarlier0 he hp).bound (readThreshold0 he).bound
  have step83 := single ha.1 H83.mem.loaded H83.running H83.pc (by unfold lengthOf;decide)
    (.bCond .CC 96) rfl rfl rfl (condBranch e.prog s83 _ 96 _ cond83) (Event.mk.injEq .. |>.mpr ⟨H83.pc,H83.sp,rfl,rfl⟩)
  refine thenRun step80 (thenRun step81 (thenRun step82 (thenRun step83 (?_))))
  by_cases no83 : a.earlier.w0 < a.threshold.w0
  · rw [ite_eq_left no83] at ok
    rw [ite_eq_left no83,decide_eq_true no83]
    exact finishOk ha _ (H83.jump 96 rfl) (show Post m a 0 s80.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no83] at ok
  rw [ite_eq_right no83,decide_eq_false no83]
  exact finishBad ha _ H83.follow (show Post m a 47 s80.mem.read8 by rw [mem];exact ok)

private theorem stagePrior1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s75 : State) (H75 : Ready e a 75 s75) (mem : s75.mem.read8 = m)
    (v0 : get s75 0 = addr a.block)
    (v1 : get s75 1 = addr a.terminal)
    (v2 : get s75 2 = addr a.parent)
    (v3 : get s75 3 = addr a.config)
    (v4 : get s75 4 = addr (payload a))
    (ok : Post m a (resultPrior1 a) m) : Runs e m a s75 (pathPrior1 e a) := by
  unfold pathPrior1
  unfold resultPrior1 at ok
  let s76 := (put s75 5 (addr (u64At s75.mem.read8 (a.parent+72)))).advancePC
  obtain ⟨step75,H76⟩ := readStep ha (s := s75) H75 5 2 72 (a.parent+72) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s75 2 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (readEarlier1 he hp).permit
  have val76 : get s76 5 = addr a.earlier.w1 := by
    rw [show get s76 5 = addr (u64At s75.mem.read8 (a.parent+72)) from rfl,
      show s75.mem.read8 = m from mem,(readEarlier1 he hp).value]
  let s77 := (put s76 6 (addr (u64At s76.mem.read8 (a.config+960)))).advancePC
  obtain ⟨step76,H77⟩ := readStep ha (s := s76) H76 6 3 960 (a.config+960) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s76 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readThreshold1 he).permit
  have val77 : get s77 6 = addr a.threshold.w1 := by
    rw [show get s77 6 = addr (u64At s76.mem.read8 (a.config+960)) from rfl,
      show s76.mem.read8 = m from mem,(readThreshold1 he).value]
  let s78 := (s77.setPState (AddWithCarry64 (get s77 5) (~~~(get s77 6)) true).2).advancePC
  have H78 := H77.flags (AddWithCarry64 (get s77 5) (~~~(get s77 6)) true).2
  have step77 : Fragment e s77 s78 (quiet e 77) :=
    single ha.1 H77.mem.loaded H77.running H77.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H77.pc,H77.sp,rfl,rfl⟩)
  have cond78 : ConditionHolds .CC s78.pstate = decide (a.earlier.w1 < a.threshold.w1) := by
    change ConditionHolds _ (AddWithCarry64 (get s77 5) (~~~(get s77 6)) true).2 = _
    rw [(show get s77 5 = addr a.earlier.w1 from val76),(show get s77 6 = addr a.threshold.w1 from val77)]
    exact compareLT (readEarlier1 he hp).bound (readThreshold1 he).bound
  have step78 := single ha.1 H78.mem.loaded H78.running H78.pc (by unfold lengthOf;decide)
    (.bCond .CC 116) rfl rfl rfl (condBranch e.prog s78 _ 116 _ cond78) (Event.mk.injEq .. |>.mpr ⟨H78.pc,H78.sp,rfl,rfl⟩)
  refine thenRun step75 (thenRun step76 (thenRun step77 (thenRun step78 (?_))))
  by_cases no78 : a.earlier.w1 < a.threshold.w1
  · rw [ite_eq_left no78] at ok
    rw [ite_eq_left no78,decide_eq_true no78]
    exact finishOk ha _ (H78.jump 116 rfl) (show Post m a 0 s75.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no78] at ok
  rw [ite_eq_right no78,decide_eq_false no78]
  let s79 := s78.advancePC
  have H79 : Ready e a 79 s79 := H78.follow
  have cond79 : ConditionHolds .NE s79.pstate = decide (a.threshold.w1 < a.earlier.w1) := by
    change ConditionHolds _ (AddWithCarry64 (get s77 5) (~~~(get s77 6)) true).2 = _
    rw [(show get s77 5 = addr a.earlier.w1 from val76),(show get s77 6 = addr a.threshold.w1 from val77)]
    rw [compareNE (readEarlier1 he hp).bound (readThreshold1 he).bound]
    exact decide_eq_decide.mpr (by omega)
  have step79 := single ha.1 H79.mem.loaded H79.running H79.pc (by unfold lengthOf;decide)
    (.bCond .NE 20) rfl rfl rfl (condBranch e.prog s79 _ 20 _ cond79) (Event.mk.injEq .. |>.mpr ⟨H79.pc,H79.sp,rfl,rfl⟩)
  refine thenRun step79 ?_
  by_cases no79 : a.threshold.w1 < a.earlier.w1
  · rw [ite_eq_left no79] at ok
    rw [ite_eq_left no79,decide_eq_true no79]
    exact finishBad ha _ (H79.jump 20 rfl) (show Post m a 47 s75.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no79] at ok
  rw [ite_eq_right no79,decide_eq_false no79]
  exact stagePrior0 ha he ht hp _ H79.follow mem v0 v1 v2 v3 v4 ok

private theorem stagePrior2 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s70 : State) (H70 : Ready e a 70 s70) (mem : s70.mem.read8 = m)
    (v0 : get s70 0 = addr a.block)
    (v1 : get s70 1 = addr a.terminal)
    (v2 : get s70 2 = addr a.parent)
    (v3 : get s70 3 = addr a.config)
    (v4 : get s70 4 = addr (payload a))
    (ok : Post m a (resultPrior2 a) m) : Runs e m a s70 (pathPrior2 e a) := by
  unfold pathPrior2
  unfold resultPrior2 at ok
  let s71 := (put s70 5 (addr (u64At s70.mem.read8 (a.parent+80)))).advancePC
  obtain ⟨step70,H71⟩ := readStep ha (s := s70) H70 5 2 80 (a.parent+80) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s70 2 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (readEarlier2 he hp).permit
  have val71 : get s71 5 = addr a.earlier.w2 := by
    rw [show get s71 5 = addr (u64At s70.mem.read8 (a.parent+80)) from rfl,
      show s70.mem.read8 = m from mem,(readEarlier2 he hp).value]
  let s72 := (put s71 6 (addr (u64At s71.mem.read8 (a.config+968)))).advancePC
  obtain ⟨step71,H72⟩ := readStep ha (s := s71) H71 6 3 968 (a.config+968) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s71 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readThreshold2 he).permit
  have val72 : get s72 6 = addr a.threshold.w2 := by
    rw [show get s72 6 = addr (u64At s71.mem.read8 (a.config+968)) from rfl,
      show s71.mem.read8 = m from mem,(readThreshold2 he).value]
  let s73 := (s72.setPState (AddWithCarry64 (get s72 5) (~~~(get s72 6)) true).2).advancePC
  have H73 := H72.flags (AddWithCarry64 (get s72 5) (~~~(get s72 6)) true).2
  have step72 : Fragment e s72 s73 (quiet e 72) :=
    single ha.1 H72.mem.loaded H72.running H72.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  have cond73 : ConditionHolds .CC s73.pstate = decide (a.earlier.w2 < a.threshold.w2) := by
    change ConditionHolds _ (AddWithCarry64 (get s72 5) (~~~(get s72 6)) true).2 = _
    rw [(show get s72 5 = addr a.earlier.w2 from val71),(show get s72 6 = addr a.threshold.w2 from val72)]
    exact compareLT (readEarlier2 he hp).bound (readThreshold2 he).bound
  have step73 := single ha.1 H73.mem.loaded H73.running H73.pc (by unfold lengthOf;decide)
    (.bCond .CC 136) rfl rfl rfl (condBranch e.prog s73 _ 136 _ cond73) (Event.mk.injEq .. |>.mpr ⟨H73.pc,H73.sp,rfl,rfl⟩)
  refine thenRun step70 (thenRun step71 (thenRun step72 (thenRun step73 (?_))))
  by_cases no73 : a.earlier.w2 < a.threshold.w2
  · rw [ite_eq_left no73] at ok
    rw [ite_eq_left no73,decide_eq_true no73]
    exact finishOk ha _ (H73.jump 136 rfl) (show Post m a 0 s70.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no73] at ok
  rw [ite_eq_right no73,decide_eq_false no73]
  let s74 := s73.advancePC
  have H74 : Ready e a 74 s74 := H73.follow
  have cond74 : ConditionHolds .NE s74.pstate = decide (a.threshold.w2 < a.earlier.w2) := by
    change ConditionHolds _ (AddWithCarry64 (get s72 5) (~~~(get s72 6)) true).2 = _
    rw [(show get s72 5 = addr a.earlier.w2 from val71),(show get s72 6 = addr a.threshold.w2 from val72)]
    rw [compareNE (readEarlier2 he hp).bound (readThreshold2 he).bound]
    exact decide_eq_decide.mpr (by omega)
  have step74 := single ha.1 H74.mem.loaded H74.running H74.pc (by unfold lengthOf;decide)
    (.bCond .NE 40) rfl rfl rfl (condBranch e.prog s74 _ 40 _ cond74) (Event.mk.injEq .. |>.mpr ⟨H74.pc,H74.sp,rfl,rfl⟩)
  refine thenRun step74 ?_
  by_cases no74 : a.threshold.w2 < a.earlier.w2
  · rw [ite_eq_left no74] at ok
    rw [ite_eq_left no74,decide_eq_true no74]
    exact finishBad ha _ (H74.jump 40 rfl) (show Post m a 47 s70.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no74] at ok
  rw [ite_eq_right no74,decide_eq_false no74]
  exact stagePrior1 ha he ht hp _ H74.follow mem v0 v1 v2 v3 v4 ok

private theorem stagePrior3 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s65 : State) (H65 : Ready e a 65 s65) (mem : s65.mem.read8 = m)
    (v0 : get s65 0 = addr a.block)
    (v1 : get s65 1 = addr a.terminal)
    (v2 : get s65 2 = addr a.parent)
    (v3 : get s65 3 = addr a.config)
    (v4 : get s65 4 = addr (payload a))
    (ok : Post m a (resultPrior3 a) m) : Runs e m a s65 (pathPrior3 e a) := by
  unfold pathPrior3
  unfold resultPrior3 at ok
  let s66 := (put s65 5 (addr (u64At s65.mem.read8 (a.parent+88)))).advancePC
  obtain ⟨step65,H66⟩ := readStep ha (s := s65) H65 5 2 88 (a.parent+88) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s65 2 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (readEarlier3 he hp).permit
  have val66 : get s66 5 = addr a.earlier.w3 := by
    rw [show get s66 5 = addr (u64At s65.mem.read8 (a.parent+88)) from rfl,
      show s65.mem.read8 = m from mem,(readEarlier3 he hp).value]
  let s67 := (put s66 6 (addr (u64At s66.mem.read8 (a.config+976)))).advancePC
  obtain ⟨step66,H67⟩ := readStep ha (s := s66) H66 6 3 976 (a.config+976) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s66 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readThreshold3 he).permit
  have val67 : get s67 6 = addr a.threshold.w3 := by
    rw [show get s67 6 = addr (u64At s66.mem.read8 (a.config+976)) from rfl,
      show s66.mem.read8 = m from mem,(readThreshold3 he).value]
  let s68 := (s67.setPState (AddWithCarry64 (get s67 5) (~~~(get s67 6)) true).2).advancePC
  have H68 := H67.flags (AddWithCarry64 (get s67 5) (~~~(get s67 6)) true).2
  have step67 : Fragment e s67 s68 (quiet e 67) :=
    single ha.1 H67.mem.loaded H67.running H67.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H67.pc,H67.sp,rfl,rfl⟩)
  have cond68 : ConditionHolds .CC s68.pstate = decide (a.earlier.w3 < a.threshold.w3) := by
    change ConditionHolds _ (AddWithCarry64 (get s67 5) (~~~(get s67 6)) true).2 = _
    rw [(show get s67 5 = addr a.earlier.w3 from val66),(show get s67 6 = addr a.threshold.w3 from val67)]
    exact compareLT (readEarlier3 he hp).bound (readThreshold3 he).bound
  have step68 := single ha.1 H68.mem.loaded H68.running H68.pc (by unfold lengthOf;decide)
    (.bCond .CC 156) rfl rfl rfl (condBranch e.prog s68 _ 156 _ cond68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  refine thenRun step65 (thenRun step66 (thenRun step67 (thenRun step68 (?_))))
  by_cases no68 : a.earlier.w3 < a.threshold.w3
  · rw [ite_eq_left no68] at ok
    rw [ite_eq_left no68,decide_eq_true no68]
    exact finishOk ha _ (H68.jump 156 rfl) (show Post m a 0 s65.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no68] at ok
  rw [ite_eq_right no68,decide_eq_false no68]
  let s69 := s68.advancePC
  have H69 : Ready e a 69 s69 := H68.follow
  have cond69 : ConditionHolds .NE s69.pstate = decide (a.threshold.w3 < a.earlier.w3) := by
    change ConditionHolds _ (AddWithCarry64 (get s67 5) (~~~(get s67 6)) true).2 = _
    rw [(show get s67 5 = addr a.earlier.w3 from val66),(show get s67 6 = addr a.threshold.w3 from val67)]
    rw [compareNE (readEarlier3 he hp).bound (readThreshold3 he).bound]
    exact decide_eq_decide.mpr (by omega)
  have step69 := single ha.1 H69.mem.loaded H69.running H69.pc (by unfold lengthOf;decide)
    (.bCond .NE 60) rfl rfl rfl (condBranch e.prog s69 _ 60 _ cond69) (Event.mk.injEq .. |>.mpr ⟨H69.pc,H69.sp,rfl,rfl⟩)
  refine thenRun step69 ?_
  by_cases no69 : a.threshold.w3 < a.earlier.w3
  · rw [ite_eq_left no69] at ok
    rw [ite_eq_left no69,decide_eq_true no69]
    exact finishBad ha _ (H69.jump 60 rfl) (show Post m a 47 s65.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no69] at ok
  rw [ite_eq_right no69,decide_eq_false no69]
  exact stagePrior2 ha he ht hp _ H69.follow mem v0 v1 v2 v3 v4 ok

private theorem stageReached0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s61 : State) (H61 : Ready e a 61 s61) (mem : s61.mem.read8 = m)
    (v0 : get s61 0 = addr a.block)
    (v1 : get s61 1 = addr a.terminal)
    (v2 : get s61 2 = addr a.parent)
    (v3 : get s61 3 = addr a.config)
    (v4 : get s61 4 = addr (payload a))
    (ok : Post m a (resultReached0 a) m) : Runs e m a s61 (pathReached0 e a) := by
  unfold pathReached0
  unfold resultReached0 at ok
  let s62 := (put s61 5 (addr (u64At s61.mem.read8 (a.terminal+64)))).advancePC
  obtain ⟨step61,H62⟩ := readStep ha (s := s61) H61 5 1 64 (a.terminal+64) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s61 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readTotal0 he ht).permit
  have val62 : get s62 5 = addr a.total.w0 := by
    rw [show get s62 5 = addr (u64At s61.mem.read8 (a.terminal+64)) from rfl,
      show s61.mem.read8 = m from mem,(readTotal0 he ht).value]
  let s63 := (put s62 6 (addr (u64At s62.mem.read8 (a.config+952)))).advancePC
  obtain ⟨step62,H63⟩ := readStep ha (s := s62) H62 6 3 952 (a.config+952) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s62 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readThreshold0 he).permit
  have val63 : get s63 6 = addr a.threshold.w0 := by
    rw [show get s63 6 = addr (u64At s62.mem.read8 (a.config+952)) from rfl,
      show s62.mem.read8 = m from mem,(readThreshold0 he).value]
  let s64 := (s63.setPState (AddWithCarry64 (get s63 5) (~~~(get s63 6)) true).2).advancePC
  have H64 := H63.flags (AddWithCarry64 (get s63 5) (~~~(get s63 6)) true).2
  have step63 : Fragment e s63 s64 (quiet e 63) :=
    single ha.1 H63.mem.loaded H63.running H63.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H63.pc,H63.sp,rfl,rfl⟩)
  have cond64 : ConditionHolds .CC s64.pstate = decide (a.total.w0 < a.threshold.w0) := by
    change ConditionHolds _ (AddWithCarry64 (get s63 5) (~~~(get s63 6)) true).2 = _
    rw [(show get s63 5 = addr a.total.w0 from val62),(show get s63 6 = addr a.threshold.w0 from val63)]
    exact compareLT (readTotal0 he ht).bound (readThreshold0 he).bound
  have step64 := single ha.1 H64.mem.loaded H64.running H64.pc (by unfold lengthOf;decide)
    (.bCond .CC 80) rfl rfl rfl (condBranch e.prog s64 _ 80 _ cond64) (Event.mk.injEq .. |>.mpr ⟨H64.pc,H64.sp,rfl,rfl⟩)
  refine thenRun step61 (thenRun step62 (thenRun step63 (thenRun step64 (?_))))
  by_cases no64 : a.total.w0 < a.threshold.w0
  · rw [ite_eq_left no64] at ok
    rw [ite_eq_left no64,decide_eq_true no64]
    exact finishBad ha _ (H64.jump 80 rfl) (show Post m a 47 s61.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no64] at ok
  rw [ite_eq_right no64,decide_eq_false no64]
  exact stagePrior3 ha he ht hp _ H64.follow mem v0 v1 v2 v3 v4 ok

private theorem stageReached1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s56 : State) (H56 : Ready e a 56 s56) (mem : s56.mem.read8 = m)
    (v0 : get s56 0 = addr a.block)
    (v1 : get s56 1 = addr a.terminal)
    (v2 : get s56 2 = addr a.parent)
    (v3 : get s56 3 = addr a.config)
    (v4 : get s56 4 = addr (payload a))
    (ok : Post m a (resultReached1 a) m) : Runs e m a s56 (pathReached1 e a) := by
  unfold pathReached1
  unfold resultReached1 at ok
  let s57 := (put s56 5 (addr (u64At s56.mem.read8 (a.terminal+72)))).advancePC
  obtain ⟨step56,H57⟩ := readStep ha (s := s56) H56 5 1 72 (a.terminal+72) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s56 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readTotal1 he ht).permit
  have val57 : get s57 5 = addr a.total.w1 := by
    rw [show get s57 5 = addr (u64At s56.mem.read8 (a.terminal+72)) from rfl,
      show s56.mem.read8 = m from mem,(readTotal1 he ht).value]
  let s58 := (put s57 6 (addr (u64At s57.mem.read8 (a.config+960)))).advancePC
  obtain ⟨step57,H58⟩ := readStep ha (s := s57) H57 6 3 960 (a.config+960) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s57 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readThreshold1 he).permit
  have val58 : get s58 6 = addr a.threshold.w1 := by
    rw [show get s58 6 = addr (u64At s57.mem.read8 (a.config+960)) from rfl,
      show s57.mem.read8 = m from mem,(readThreshold1 he).value]
  let s59 := (s58.setPState (AddWithCarry64 (get s58 5) (~~~(get s58 6)) true).2).advancePC
  have H59 := H58.flags (AddWithCarry64 (get s58 5) (~~~(get s58 6)) true).2
  have step58 : Fragment e s58 s59 (quiet e 58) :=
    single ha.1 H58.mem.loaded H58.running H58.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩)
  have cond59 : ConditionHolds .CC s59.pstate = decide (a.total.w1 < a.threshold.w1) := by
    change ConditionHolds _ (AddWithCarry64 (get s58 5) (~~~(get s58 6)) true).2 = _
    rw [(show get s58 5 = addr a.total.w1 from val57),(show get s58 6 = addr a.threshold.w1 from val58)]
    exact compareLT (readTotal1 he ht).bound (readThreshold1 he).bound
  have step59 := single ha.1 H59.mem.loaded H59.running H59.pc (by unfold lengthOf;decide)
    (.bCond .CC 100) rfl rfl rfl (condBranch e.prog s59 _ 100 _ cond59) (Event.mk.injEq .. |>.mpr ⟨H59.pc,H59.sp,rfl,rfl⟩)
  refine thenRun step56 (thenRun step57 (thenRun step58 (thenRun step59 (?_))))
  by_cases no59 : a.total.w1 < a.threshold.w1
  · rw [ite_eq_left no59] at ok
    rw [ite_eq_left no59,decide_eq_true no59]
    exact finishBad ha _ (H59.jump 100 rfl) (show Post m a 47 s56.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no59] at ok
  rw [ite_eq_right no59,decide_eq_false no59]
  let s60 := s59.advancePC
  have H60 : Ready e a 60 s60 := H59.follow
  have cond60 : ConditionHolds .NE s60.pstate = decide (a.threshold.w1 < a.total.w1) := by
    change ConditionHolds _ (AddWithCarry64 (get s58 5) (~~~(get s58 6)) true).2 = _
    rw [(show get s58 5 = addr a.total.w1 from val57),(show get s58 6 = addr a.threshold.w1 from val58)]
    rw [compareNE (readTotal1 he ht).bound (readThreshold1 he).bound]
    exact decide_eq_decide.mpr (by omega)
  have step60 := single ha.1 H60.mem.loaded H60.running H60.pc (by unfold lengthOf;decide)
    (.bCond .NE 20) rfl rfl rfl (condBranch e.prog s60 _ 20 _ cond60) (Event.mk.injEq .. |>.mpr ⟨H60.pc,H60.sp,rfl,rfl⟩)
  refine thenRun step60 ?_
  by_cases no60 : a.threshold.w1 < a.total.w1
  · rw [ite_eq_left no60] at ok
    rw [ite_eq_left no60,decide_eq_true no60]
    exact stagePrior3 ha he ht hp _ (H60.jump 20 rfl) mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no60] at ok
  rw [ite_eq_right no60,decide_eq_false no60]
  exact stageReached0 ha he ht hp _ H60.follow mem v0 v1 v2 v3 v4 ok

private theorem stageReached2 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s51 : State) (H51 : Ready e a 51 s51) (mem : s51.mem.read8 = m)
    (v0 : get s51 0 = addr a.block)
    (v1 : get s51 1 = addr a.terminal)
    (v2 : get s51 2 = addr a.parent)
    (v3 : get s51 3 = addr a.config)
    (v4 : get s51 4 = addr (payload a))
    (ok : Post m a (resultReached2 a) m) : Runs e m a s51 (pathReached2 e a) := by
  unfold pathReached2
  unfold resultReached2 at ok
  let s52 := (put s51 5 (addr (u64At s51.mem.read8 (a.terminal+80)))).advancePC
  obtain ⟨step51,H52⟩ := readStep ha (s := s51) H51 5 1 80 (a.terminal+80) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s51 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readTotal2 he ht).permit
  have val52 : get s52 5 = addr a.total.w2 := by
    rw [show get s52 5 = addr (u64At s51.mem.read8 (a.terminal+80)) from rfl,
      show s51.mem.read8 = m from mem,(readTotal2 he ht).value]
  let s53 := (put s52 6 (addr (u64At s52.mem.read8 (a.config+968)))).advancePC
  obtain ⟨step52,H53⟩ := readStep ha (s := s52) H52 6 3 968 (a.config+968) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s52 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readThreshold2 he).permit
  have val53 : get s53 6 = addr a.threshold.w2 := by
    rw [show get s53 6 = addr (u64At s52.mem.read8 (a.config+968)) from rfl,
      show s52.mem.read8 = m from mem,(readThreshold2 he).value]
  let s54 := (s53.setPState (AddWithCarry64 (get s53 5) (~~~(get s53 6)) true).2).advancePC
  have H54 := H53.flags (AddWithCarry64 (get s53 5) (~~~(get s53 6)) true).2
  have step53 : Fragment e s53 s54 (quiet e 53) :=
    single ha.1 H53.mem.loaded H53.running H53.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H53.pc,H53.sp,rfl,rfl⟩)
  have cond54 : ConditionHolds .CC s54.pstate = decide (a.total.w2 < a.threshold.w2) := by
    change ConditionHolds _ (AddWithCarry64 (get s53 5) (~~~(get s53 6)) true).2 = _
    rw [(show get s53 5 = addr a.total.w2 from val52),(show get s53 6 = addr a.threshold.w2 from val53)]
    exact compareLT (readTotal2 he ht).bound (readThreshold2 he).bound
  have step54 := single ha.1 H54.mem.loaded H54.running H54.pc (by unfold lengthOf;decide)
    (.bCond .CC 120) rfl rfl rfl (condBranch e.prog s54 _ 120 _ cond54) (Event.mk.injEq .. |>.mpr ⟨H54.pc,H54.sp,rfl,rfl⟩)
  refine thenRun step51 (thenRun step52 (thenRun step53 (thenRun step54 (?_))))
  by_cases no54 : a.total.w2 < a.threshold.w2
  · rw [ite_eq_left no54] at ok
    rw [ite_eq_left no54,decide_eq_true no54]
    exact finishBad ha _ (H54.jump 120 rfl) (show Post m a 47 s51.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no54] at ok
  rw [ite_eq_right no54,decide_eq_false no54]
  let s55 := s54.advancePC
  have H55 : Ready e a 55 s55 := H54.follow
  have cond55 : ConditionHolds .NE s55.pstate = decide (a.threshold.w2 < a.total.w2) := by
    change ConditionHolds _ (AddWithCarry64 (get s53 5) (~~~(get s53 6)) true).2 = _
    rw [(show get s53 5 = addr a.total.w2 from val52),(show get s53 6 = addr a.threshold.w2 from val53)]
    rw [compareNE (readTotal2 he ht).bound (readThreshold2 he).bound]
    exact decide_eq_decide.mpr (by omega)
  have step55 := single ha.1 H55.mem.loaded H55.running H55.pc (by unfold lengthOf;decide)
    (.bCond .NE 40) rfl rfl rfl (condBranch e.prog s55 _ 40 _ cond55) (Event.mk.injEq .. |>.mpr ⟨H55.pc,H55.sp,rfl,rfl⟩)
  refine thenRun step55 ?_
  by_cases no55 : a.threshold.w2 < a.total.w2
  · rw [ite_eq_left no55] at ok
    rw [ite_eq_left no55,decide_eq_true no55]
    exact stagePrior3 ha he ht hp _ (H55.jump 40 rfl) mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no55] at ok
  rw [ite_eq_right no55,decide_eq_false no55]
  exact stageReached1 ha he ht hp _ H55.follow mem v0 v1 v2 v3 v4 ok

private theorem stageReached3 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s46 : State) (H46 : Ready e a 46 s46) (mem : s46.mem.read8 = m)
    (v0 : get s46 0 = addr a.block)
    (v1 : get s46 1 = addr a.terminal)
    (v2 : get s46 2 = addr a.parent)
    (v3 : get s46 3 = addr a.config)
    (v4 : get s46 4 = addr (payload a))
    (ok : Post m a (resultReached3 a) m) : Runs e m a s46 (pathReached3 e a) := by
  unfold pathReached3
  unfold resultReached3 at ok
  let s47 := (put s46 5 (addr (u64At s46.mem.read8 (a.terminal+88)))).advancePC
  obtain ⟨step46,H47⟩ := readStep ha (s := s46) H46 5 1 88 (a.terminal+88) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s46 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readTotal3 he ht).permit
  have val47 : get s47 5 = addr a.total.w3 := by
    rw [show get s47 5 = addr (u64At s46.mem.read8 (a.terminal+88)) from rfl,
      show s46.mem.read8 = m from mem,(readTotal3 he ht).value]
  let s48 := (put s47 6 (addr (u64At s47.mem.read8 (a.config+976)))).advancePC
  obtain ⟨step47,H48⟩ := readStep ha (s := s47) H47 6 3 976 (a.config+976) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s47 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readThreshold3 he).permit
  have val48 : get s48 6 = addr a.threshold.w3 := by
    rw [show get s48 6 = addr (u64At s47.mem.read8 (a.config+976)) from rfl,
      show s47.mem.read8 = m from mem,(readThreshold3 he).value]
  let s49 := (s48.setPState (AddWithCarry64 (get s48 5) (~~~(get s48 6)) true).2).advancePC
  have H49 := H48.flags (AddWithCarry64 (get s48 5) (~~~(get s48 6)) true).2
  have step48 : Fragment e s48 s49 (quiet e 48) :=
    single ha.1 H48.mem.loaded H48.running H48.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  have cond49 : ConditionHolds .CC s49.pstate = decide (a.total.w3 < a.threshold.w3) := by
    change ConditionHolds _ (AddWithCarry64 (get s48 5) (~~~(get s48 6)) true).2 = _
    rw [(show get s48 5 = addr a.total.w3 from val47),(show get s48 6 = addr a.threshold.w3 from val48)]
    exact compareLT (readTotal3 he ht).bound (readThreshold3 he).bound
  have step49 := single ha.1 H49.mem.loaded H49.running H49.pc (by unfold lengthOf;decide)
    (.bCond .CC 140) rfl rfl rfl (condBranch e.prog s49 _ 140 _ cond49) (Event.mk.injEq .. |>.mpr ⟨H49.pc,H49.sp,rfl,rfl⟩)
  refine thenRun step46 (thenRun step47 (thenRun step48 (thenRun step49 (?_))))
  by_cases no49 : a.total.w3 < a.threshold.w3
  · rw [ite_eq_left no49] at ok
    rw [ite_eq_left no49,decide_eq_true no49]
    exact finishBad ha _ (H49.jump 140 rfl) (show Post m a 47 s46.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no49] at ok
  rw [ite_eq_right no49,decide_eq_false no49]
  let s50 := s49.advancePC
  have H50 : Ready e a 50 s50 := H49.follow
  have cond50 : ConditionHolds .NE s50.pstate = decide (a.threshold.w3 < a.total.w3) := by
    change ConditionHolds _ (AddWithCarry64 (get s48 5) (~~~(get s48 6)) true).2 = _
    rw [(show get s48 5 = addr a.total.w3 from val47),(show get s48 6 = addr a.threshold.w3 from val48)]
    rw [compareNE (readTotal3 he ht).bound (readThreshold3 he).bound]
    exact decide_eq_decide.mpr (by omega)
  have step50 := single ha.1 H50.mem.loaded H50.running H50.pc (by unfold lengthOf;decide)
    (.bCond .NE 60) rfl rfl rfl (condBranch e.prog s50 _ 60 _ cond50) (Event.mk.injEq .. |>.mpr ⟨H50.pc,H50.sp,rfl,rfl⟩)
  refine thenRun step50 ?_
  by_cases no50 : a.threshold.w3 < a.total.w3
  · rw [ite_eq_left no50] at ok
    rw [ite_eq_left no50,decide_eq_true no50]
    exact stagePrior3 ha he ht hp _ (H50.jump 60 rfl) mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no50] at ok
  rw [ite_eq_right no50,decide_eq_false no50]
  exact stageReached2 ha he ht hp _ H50.follow mem v0 v1 v2 v3 v4 ok

private theorem stageSecond3 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s42 : State) (H42 : Ready e a 42 s42) (mem : s42.mem.read8 = m)
    (v0 : get s42 0 = addr a.block)
    (v1 : get s42 1 = addr a.terminal)
    (v2 : get s42 2 = addr a.parent)
    (v3 : get s42 3 = addr a.config)
    (v4 : get s42 4 = addr (payload a))
    (ok : Post m a (resultSecond3 a) m) : Runs e m a s42 (pathSecond3 e a) := by
  unfold pathSecond3
  unfold resultSecond3 at ok
  let s43 := (put s42 5 (addr (u64At s42.mem.read8 (a.terminal+56)))).advancePC
  obtain ⟨step42,H43⟩ := readStep ha (s := s42) H42 5 1 56 (a.terminal+56) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s42 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readLinkHash3 he ht).permit
  have val43 : get s43 5 = addr a.linkHash.w3 := by
    rw [show get s43 5 = addr (u64At s42.mem.read8 (a.terminal+56)) from rfl,
      show s42.mem.read8 = m from mem,(readLinkHash3 he ht).value]
  let s44 := (put s43 6 (addr (u64At s43.mem.read8 (a.parent+24)))).advancePC
  obtain ⟨step43,H44⟩ := readStep ha (s := s43) H43 6 2 24 (a.parent+24) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s43 2 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (readPriorHash3 he hp).permit
  have val44 : get s44 6 = addr a.priorHash.w3 := by
    rw [show get s44 6 = addr (u64At s43.mem.read8 (a.parent+24)) from rfl,
      show s43.mem.read8 = m from mem,(readPriorHash3 he hp).value]
  let s45 := (s44.setPState (AddWithCarry64 (get s44 5) (~~~(get s44 6)) true).2).advancePC
  have H45 := H44.flags (AddWithCarry64 (get s44 5) (~~~(get s44 6)) true).2
  have step44 : Fragment e s44 s45 (quiet e 44) :=
    single ha.1 H44.mem.loaded H44.running H44.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  have cond45 : ConditionHolds .NE s45.pstate = decide (a.linkHash.w3 ≠ a.priorHash.w3) := by
    change ConditionHolds _ (AddWithCarry64 (get s44 5) (~~~(get s44 6)) true).2 = _
    rw [(show get s44 5 = addr a.linkHash.w3 from val43),(show get s44 6 = addr a.priorHash.w3 from val44)]
    exact compareNE (readLinkHash3 he ht).bound (readPriorHash3 he hp).bound
  have step45 := single ha.1 H45.mem.loaded H45.running H45.pc (by unfold lengthOf;decide)
    (.bCond .NE 156) rfl rfl rfl (condBranch e.prog s45 _ 156 _ cond45) (Event.mk.injEq .. |>.mpr ⟨H45.pc,H45.sp,rfl,rfl⟩)
  refine thenRun step42 (thenRun step43 (thenRun step44 (thenRun step45 (?_))))
  by_cases no45 : a.linkHash.w3 ≠ a.priorHash.w3
  · rw [ite_eq_left no45] at ok
    rw [ite_eq_left no45,decide_eq_true no45]
    exact finishBad ha _ (H45.jump 156 rfl) (show Post m a 47 s42.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no45] at ok
  rw [ite_eq_right no45,decide_eq_false no45]
  exact stageReached3 ha he ht hp _ H45.follow mem v0 v1 v2 v3 v4 ok

private theorem stageSecond2 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s38 : State) (H38 : Ready e a 38 s38) (mem : s38.mem.read8 = m)
    (v0 : get s38 0 = addr a.block)
    (v1 : get s38 1 = addr a.terminal)
    (v2 : get s38 2 = addr a.parent)
    (v3 : get s38 3 = addr a.config)
    (v4 : get s38 4 = addr (payload a))
    (ok : Post m a (resultSecond2 a) m) : Runs e m a s38 (pathSecond2 e a) := by
  unfold pathSecond2
  unfold resultSecond2 at ok
  let s39 := (put s38 5 (addr (u64At s38.mem.read8 (a.terminal+48)))).advancePC
  obtain ⟨step38,H39⟩ := readStep ha (s := s38) H38 5 1 48 (a.terminal+48) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s38 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readLinkHash2 he ht).permit
  have val39 : get s39 5 = addr a.linkHash.w2 := by
    rw [show get s39 5 = addr (u64At s38.mem.read8 (a.terminal+48)) from rfl,
      show s38.mem.read8 = m from mem,(readLinkHash2 he ht).value]
  let s40 := (put s39 6 (addr (u64At s39.mem.read8 (a.parent+16)))).advancePC
  obtain ⟨step39,H40⟩ := readStep ha (s := s39) H39 6 2 16 (a.parent+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s39 2 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (readPriorHash2 he hp).permit
  have val40 : get s40 6 = addr a.priorHash.w2 := by
    rw [show get s40 6 = addr (u64At s39.mem.read8 (a.parent+16)) from rfl,
      show s39.mem.read8 = m from mem,(readPriorHash2 he hp).value]
  let s41 := (s40.setPState (AddWithCarry64 (get s40 5) (~~~(get s40 6)) true).2).advancePC
  have H41 := H40.flags (AddWithCarry64 (get s40 5) (~~~(get s40 6)) true).2
  have step40 : Fragment e s40 s41 (quiet e 40) :=
    single ha.1 H40.mem.loaded H40.running H40.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  have cond41 : ConditionHolds .NE s41.pstate = decide (a.linkHash.w2 ≠ a.priorHash.w2) := by
    change ConditionHolds _ (AddWithCarry64 (get s40 5) (~~~(get s40 6)) true).2 = _
    rw [(show get s40 5 = addr a.linkHash.w2 from val39),(show get s40 6 = addr a.priorHash.w2 from val40)]
    exact compareNE (readLinkHash2 he ht).bound (readPriorHash2 he hp).bound
  have step41 := single ha.1 H41.mem.loaded H41.running H41.pc (by unfold lengthOf;decide)
    (.bCond .NE 172) rfl rfl rfl (condBranch e.prog s41 _ 172 _ cond41) (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩)
  refine thenRun step38 (thenRun step39 (thenRun step40 (thenRun step41 (?_))))
  by_cases no41 : a.linkHash.w2 ≠ a.priorHash.w2
  · rw [ite_eq_left no41] at ok
    rw [ite_eq_left no41,decide_eq_true no41]
    exact finishBad ha _ (H41.jump 172 rfl) (show Post m a 47 s38.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no41] at ok
  rw [ite_eq_right no41,decide_eq_false no41]
  exact stageSecond3 ha he ht hp _ H41.follow mem v0 v1 v2 v3 v4 ok

private theorem stageSecond1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s34 : State) (H34 : Ready e a 34 s34) (mem : s34.mem.read8 = m)
    (v0 : get s34 0 = addr a.block)
    (v1 : get s34 1 = addr a.terminal)
    (v2 : get s34 2 = addr a.parent)
    (v3 : get s34 3 = addr a.config)
    (v4 : get s34 4 = addr (payload a))
    (ok : Post m a (resultSecond1 a) m) : Runs e m a s34 (pathSecond1 e a) := by
  unfold pathSecond1
  unfold resultSecond1 at ok
  let s35 := (put s34 5 (addr (u64At s34.mem.read8 (a.terminal+40)))).advancePC
  obtain ⟨step34,H35⟩ := readStep ha (s := s34) H34 5 1 40 (a.terminal+40) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s34 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readLinkHash1 he ht).permit
  have val35 : get s35 5 = addr a.linkHash.w1 := by
    rw [show get s35 5 = addr (u64At s34.mem.read8 (a.terminal+40)) from rfl,
      show s34.mem.read8 = m from mem,(readLinkHash1 he ht).value]
  let s36 := (put s35 6 (addr (u64At s35.mem.read8 (a.parent+8)))).advancePC
  obtain ⟨step35,H36⟩ := readStep ha (s := s35) H35 6 2 8 (a.parent+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s35 2 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (readPriorHash1 he hp).permit
  have val36 : get s36 6 = addr a.priorHash.w1 := by
    rw [show get s36 6 = addr (u64At s35.mem.read8 (a.parent+8)) from rfl,
      show s35.mem.read8 = m from mem,(readPriorHash1 he hp).value]
  let s37 := (s36.setPState (AddWithCarry64 (get s36 5) (~~~(get s36 6)) true).2).advancePC
  have H37 := H36.flags (AddWithCarry64 (get s36 5) (~~~(get s36 6)) true).2
  have step36 : Fragment e s36 s37 (quiet e 36) :=
    single ha.1 H36.mem.loaded H36.running H36.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩)
  have cond37 : ConditionHolds .NE s37.pstate = decide (a.linkHash.w1 ≠ a.priorHash.w1) := by
    change ConditionHolds _ (AddWithCarry64 (get s36 5) (~~~(get s36 6)) true).2 = _
    rw [(show get s36 5 = addr a.linkHash.w1 from val35),(show get s36 6 = addr a.priorHash.w1 from val36)]
    exact compareNE (readLinkHash1 he ht).bound (readPriorHash1 he hp).bound
  have step37 := single ha.1 H37.mem.loaded H37.running H37.pc (by unfold lengthOf;decide)
    (.bCond .NE 188) rfl rfl rfl (condBranch e.prog s37 _ 188 _ cond37) (Event.mk.injEq .. |>.mpr ⟨H37.pc,H37.sp,rfl,rfl⟩)
  refine thenRun step34 (thenRun step35 (thenRun step36 (thenRun step37 (?_))))
  by_cases no37 : a.linkHash.w1 ≠ a.priorHash.w1
  · rw [ite_eq_left no37] at ok
    rw [ite_eq_left no37,decide_eq_true no37]
    exact finishBad ha _ (H37.jump 188 rfl) (show Post m a 47 s34.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no37] at ok
  rw [ite_eq_right no37,decide_eq_false no37]
  exact stageSecond2 ha he ht hp _ H37.follow mem v0 v1 v2 v3 v4 ok

private theorem stageSecond0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s30 : State) (H30 : Ready e a 30 s30) (mem : s30.mem.read8 = m)
    (v0 : get s30 0 = addr a.block)
    (v1 : get s30 1 = addr a.terminal)
    (v2 : get s30 2 = addr a.parent)
    (v3 : get s30 3 = addr a.config)
    (v4 : get s30 4 = addr (payload a))
    (ok : Post m a (resultSecond0 a) m) : Runs e m a s30 (pathSecond0 e a) := by
  unfold pathSecond0
  unfold resultSecond0 at ok
  let s31 := (put s30 5 (addr (u64At s30.mem.read8 (a.terminal+32)))).advancePC
  obtain ⟨step30,H31⟩ := readStep ha (s := s30) H30 5 1 32 (a.terminal+32) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s30 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readLinkHash0 he ht).permit
  have val31 : get s31 5 = addr a.linkHash.w0 := by
    rw [show get s31 5 = addr (u64At s30.mem.read8 (a.terminal+32)) from rfl,
      show s30.mem.read8 = m from mem,(readLinkHash0 he ht).value]
  let s32 := (put s31 6 (addr (u64At s31.mem.read8 a.parent))).advancePC
  obtain ⟨step31,H32⟩ := readStep ha (s := s31) H31 6 2 0 a.parent (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s31 2 = addr a.parent from v2),← BitVec.ofNat_add] <;> rfl)
    (readPriorHash0 he hp).permit
  have val32 : get s32 6 = addr a.priorHash.w0 := by
    rw [show get s32 6 = addr (u64At s31.mem.read8 a.parent) from rfl,
      show s31.mem.read8 = m from mem,(readPriorHash0 he hp).value]
  let s33 := (s32.setPState (AddWithCarry64 (get s32 5) (~~~(get s32 6)) true).2).advancePC
  have H33 := H32.flags (AddWithCarry64 (get s32 5) (~~~(get s32 6)) true).2
  have step32 : Fragment e s32 s33 (quiet e 32) :=
    single ha.1 H32.mem.loaded H32.running H32.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩)
  have cond33 : ConditionHolds .NE s33.pstate = decide (a.linkHash.w0 ≠ a.priorHash.w0) := by
    change ConditionHolds _ (AddWithCarry64 (get s32 5) (~~~(get s32 6)) true).2 = _
    rw [(show get s32 5 = addr a.linkHash.w0 from val31),(show get s32 6 = addr a.priorHash.w0 from val32)]
    exact compareNE (readLinkHash0 he ht).bound (readPriorHash0 he hp).bound
  have step33 := single ha.1 H33.mem.loaded H33.running H33.pc (by unfold lengthOf;decide)
    (.bCond .NE 204) rfl rfl rfl (condBranch e.prog s33 _ 204 _ cond33) (Event.mk.injEq .. |>.mpr ⟨H33.pc,H33.sp,rfl,rfl⟩)
  refine thenRun step30 (thenRun step31 (thenRun step32 (thenRun step33 (?_))))
  by_cases no33 : a.linkHash.w0 ≠ a.priorHash.w0
  · rw [ite_eq_left no33] at ok
    rw [ite_eq_left no33,decide_eq_true no33]
    exact finishBad ha _ (H33.jump 204 rfl) (show Post m a 47 s30.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no33] at ok
  rw [ite_eq_right no33,decide_eq_false no33]
  exact stageSecond1 ha he ht hp _ H33.follow mem v0 v1 v2 v3 v4 ok

private theorem stageFirst3 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s26 : State) (H26 : Ready e a 26 s26) (mem : s26.mem.read8 = m)
    (v0 : get s26 0 = addr a.block)
    (v1 : get s26 1 = addr a.terminal)
    (v2 : get s26 2 = addr a.parent)
    (v3 : get s26 3 = addr a.config)
    (v4 : get s26 4 = addr (payload a))
    (ok : Post m a (resultFirst3 a) m) : Runs e m a s26 (pathFirst3 e a) := by
  unfold pathFirst3
  unfold resultFirst3 at ok
  let s27 := (put s26 5 (addr (u64At s26.mem.read8 ((payload a)+32)))).advancePC
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 5 4 32 ((payload a)+32) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s26 4 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (readPayloadHash3 he).permit
  have val27 : get s27 5 = addr a.payloadHash.w3 := by
    rw [show get s27 5 = addr (u64At s26.mem.read8 ((payload a)+32)) from rfl,
      show s26.mem.read8 = m from mem,(readPayloadHash3 he).value]
  let s28 := (put s27 6 (addr (u64At s27.mem.read8 (a.terminal+24)))).advancePC
  obtain ⟨step27,H28⟩ := readStep ha (s := s27) H27 6 1 24 (a.terminal+24) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s27 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readTerminalHash3 he ht).permit
  have val28 : get s28 6 = addr a.terminalHash.w3 := by
    rw [show get s28 6 = addr (u64At s27.mem.read8 (a.terminal+24)) from rfl,
      show s27.mem.read8 = m from mem,(readTerminalHash3 he ht).value]
  let s29 := (s28.setPState (AddWithCarry64 (get s28 5) (~~~(get s28 6)) true).2).advancePC
  have H29 := H28.flags (AddWithCarry64 (get s28 5) (~~~(get s28 6)) true).2
  have step28 : Fragment e s28 s29 (quiet e 28) :=
    single ha.1 H28.mem.loaded H28.running H28.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have cond29 : ConditionHolds .NE s29.pstate = decide (a.payloadHash.w3 ≠ a.terminalHash.w3) := by
    change ConditionHolds _ (AddWithCarry64 (get s28 5) (~~~(get s28 6)) true).2 = _
    rw [(show get s28 5 = addr a.payloadHash.w3 from val27),(show get s28 6 = addr a.terminalHash.w3 from val28)]
    exact compareNE (readPayloadHash3 he).bound (readTerminalHash3 he ht).bound
  have step29 := single ha.1 H29.mem.loaded H29.running H29.pc (by unfold lengthOf;decide)
    (.bCond .NE 220) rfl rfl rfl (condBranch e.prog s29 _ 220 _ cond29) (Event.mk.injEq .. |>.mpr ⟨H29.pc,H29.sp,rfl,rfl⟩)
  refine thenRun step26 (thenRun step27 (thenRun step28 (thenRun step29 (?_))))
  by_cases no29 : a.payloadHash.w3 ≠ a.terminalHash.w3
  · rw [ite_eq_left no29] at ok
    rw [ite_eq_left no29,decide_eq_true no29]
    exact finishBad ha _ (H29.jump 220 rfl) (show Post m a 47 s26.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no29] at ok
  rw [ite_eq_right no29,decide_eq_false no29]
  exact stageSecond0 ha he ht hp _ H29.follow mem v0 v1 v2 v3 v4 ok

private theorem stageFirst2 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s22 : State) (H22 : Ready e a 22 s22) (mem : s22.mem.read8 = m)
    (v0 : get s22 0 = addr a.block)
    (v1 : get s22 1 = addr a.terminal)
    (v2 : get s22 2 = addr a.parent)
    (v3 : get s22 3 = addr a.config)
    (v4 : get s22 4 = addr (payload a))
    (ok : Post m a (resultFirst2 a) m) : Runs e m a s22 (pathFirst2 e a) := by
  unfold pathFirst2
  unfold resultFirst2 at ok
  let s23 := (put s22 5 (addr (u64At s22.mem.read8 ((payload a)+24)))).advancePC
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 5 4 24 ((payload a)+24) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s22 4 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (readPayloadHash2 he).permit
  have val23 : get s23 5 = addr a.payloadHash.w2 := by
    rw [show get s23 5 = addr (u64At s22.mem.read8 ((payload a)+24)) from rfl,
      show s22.mem.read8 = m from mem,(readPayloadHash2 he).value]
  let s24 := (put s23 6 (addr (u64At s23.mem.read8 (a.terminal+16)))).advancePC
  obtain ⟨step23,H24⟩ := readStep ha (s := s23) H23 6 1 16 (a.terminal+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s23 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readTerminalHash2 he ht).permit
  have val24 : get s24 6 = addr a.terminalHash.w2 := by
    rw [show get s24 6 = addr (u64At s23.mem.read8 (a.terminal+16)) from rfl,
      show s23.mem.read8 = m from mem,(readTerminalHash2 he ht).value]
  let s25 := (s24.setPState (AddWithCarry64 (get s24 5) (~~~(get s24 6)) true).2).advancePC
  have H25 := H24.flags (AddWithCarry64 (get s24 5) (~~~(get s24 6)) true).2
  have step24 : Fragment e s24 s25 (quiet e 24) :=
    single ha.1 H24.mem.loaded H24.running H24.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  have cond25 : ConditionHolds .NE s25.pstate = decide (a.payloadHash.w2 ≠ a.terminalHash.w2) := by
    change ConditionHolds _ (AddWithCarry64 (get s24 5) (~~~(get s24 6)) true).2 = _
    rw [(show get s24 5 = addr a.payloadHash.w2 from val23),(show get s24 6 = addr a.terminalHash.w2 from val24)]
    exact compareNE (readPayloadHash2 he).bound (readTerminalHash2 he ht).bound
  have step25 := single ha.1 H25.mem.loaded H25.running H25.pc (by unfold lengthOf;decide)
    (.bCond .NE 236) rfl rfl rfl (condBranch e.prog s25 _ 236 _ cond25) (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩)
  refine thenRun step22 (thenRun step23 (thenRun step24 (thenRun step25 (?_))))
  by_cases no25 : a.payloadHash.w2 ≠ a.terminalHash.w2
  · rw [ite_eq_left no25] at ok
    rw [ite_eq_left no25,decide_eq_true no25]
    exact finishBad ha _ (H25.jump 236 rfl) (show Post m a 47 s22.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no25] at ok
  rw [ite_eq_right no25,decide_eq_false no25]
  exact stageFirst3 ha he ht hp _ H25.follow mem v0 v1 v2 v3 v4 ok

private theorem stageFirst1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s18 : State) (H18 : Ready e a 18 s18) (mem : s18.mem.read8 = m)
    (v0 : get s18 0 = addr a.block)
    (v1 : get s18 1 = addr a.terminal)
    (v2 : get s18 2 = addr a.parent)
    (v3 : get s18 3 = addr a.config)
    (v4 : get s18 4 = addr (payload a))
    (ok : Post m a (resultFirst1 a) m) : Runs e m a s18 (pathFirst1 e a) := by
  unfold pathFirst1
  unfold resultFirst1 at ok
  let s19 := (put s18 5 (addr (u64At s18.mem.read8 ((payload a)+16)))).advancePC
  obtain ⟨step18,H19⟩ := readStep ha (s := s18) H18 5 4 16 ((payload a)+16) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s18 4 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (readPayloadHash1 he).permit
  have val19 : get s19 5 = addr a.payloadHash.w1 := by
    rw [show get s19 5 = addr (u64At s18.mem.read8 ((payload a)+16)) from rfl,
      show s18.mem.read8 = m from mem,(readPayloadHash1 he).value]
  let s20 := (put s19 6 (addr (u64At s19.mem.read8 (a.terminal+8)))).advancePC
  obtain ⟨step19,H20⟩ := readStep ha (s := s19) H19 6 1 8 (a.terminal+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s19 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readTerminalHash1 he ht).permit
  have val20 : get s20 6 = addr a.terminalHash.w1 := by
    rw [show get s20 6 = addr (u64At s19.mem.read8 (a.terminal+8)) from rfl,
      show s19.mem.read8 = m from mem,(readTerminalHash1 he ht).value]
  let s21 := (s20.setPState (AddWithCarry64 (get s20 5) (~~~(get s20 6)) true).2).advancePC
  have H21 := H20.flags (AddWithCarry64 (get s20 5) (~~~(get s20 6)) true).2
  have step20 : Fragment e s20 s21 (quiet e 20) :=
    single ha.1 H20.mem.loaded H20.running H20.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have cond21 : ConditionHolds .NE s21.pstate = decide (a.payloadHash.w1 ≠ a.terminalHash.w1) := by
    change ConditionHolds _ (AddWithCarry64 (get s20 5) (~~~(get s20 6)) true).2 = _
    rw [(show get s20 5 = addr a.payloadHash.w1 from val19),(show get s20 6 = addr a.terminalHash.w1 from val20)]
    exact compareNE (readPayloadHash1 he).bound (readTerminalHash1 he ht).bound
  have step21 := single ha.1 H21.mem.loaded H21.running H21.pc (by unfold lengthOf;decide)
    (.bCond .NE 252) rfl rfl rfl (condBranch e.prog s21 _ 252 _ cond21) (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩)
  refine thenRun step18 (thenRun step19 (thenRun step20 (thenRun step21 (?_))))
  by_cases no21 : a.payloadHash.w1 ≠ a.terminalHash.w1
  · rw [ite_eq_left no21] at ok
    rw [ite_eq_left no21,decide_eq_true no21]
    exact finishBad ha _ (H21.jump 252 rfl) (show Post m a 47 s18.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no21] at ok
  rw [ite_eq_right no21,decide_eq_false no21]
  exact stageFirst2 ha he ht hp _ H21.follow mem v0 v1 v2 v3 v4 ok

private theorem stageFirst0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0) (hp : a.parent ≠ 0)
    (s14 : State) (H14 : Ready e a 14 s14) (mem : s14.mem.read8 = m)
    (v0 : get s14 0 = addr a.block)
    (v1 : get s14 1 = addr a.terminal)
    (v2 : get s14 2 = addr a.parent)
    (v3 : get s14 3 = addr a.config)
    (v4 : get s14 4 = addr (payload a))
    (ok : Post m a (resultFirst0 a) m) : Runs e m a s14 (pathFirst0 e a) := by
  unfold pathFirst0
  unfold resultFirst0 at ok
  let s15 := (put s14 5 (addr (u64At s14.mem.read8 ((payload a)+8)))).advancePC
  obtain ⟨step14,H15⟩ := readStep ha (s := s14) H14 5 4 8 ((payload a)+8) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s14 4 = addr (payload a) from v4),← BitVec.ofNat_add] <;> rfl)
    (readPayloadHash0 he).permit
  have val15 : get s15 5 = addr a.payloadHash.w0 := by
    rw [show get s15 5 = addr (u64At s14.mem.read8 ((payload a)+8)) from rfl,
      show s14.mem.read8 = m from mem,(readPayloadHash0 he).value]
  let s16 := (put s15 6 (addr (u64At s15.mem.read8 a.terminal))).advancePC
  obtain ⟨step15,H16⟩ := readStep ha (s := s15) H15 6 1 0 a.terminal (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s15 1 = addr a.terminal from v1),← BitVec.ofNat_add] <;> rfl)
    (readTerminalHash0 he ht).permit
  have val16 : get s16 6 = addr a.terminalHash.w0 := by
    rw [show get s16 6 = addr (u64At s15.mem.read8 a.terminal) from rfl,
      show s15.mem.read8 = m from mem,(readTerminalHash0 he ht).value]
  let s17 := (s16.setPState (AddWithCarry64 (get s16 5) (~~~(get s16 6)) true).2).advancePC
  have H17 := H16.flags (AddWithCarry64 (get s16 5) (~~~(get s16 6)) true).2
  have step16 : Fragment e s16 s17 (quiet e 16) :=
    single ha.1 H16.mem.loaded H16.running H16.pc (by unfold lengthOf;decide)
    (.addSubShift .W64 .SUBS .xzr (r 5) (r 6) .LSL 0) rfl rfl rfl (cmpStep _ _ _ _) (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩)
  have cond17 : ConditionHolds .NE s17.pstate = decide (a.payloadHash.w0 ≠ a.terminalHash.w0) := by
    change ConditionHolds _ (AddWithCarry64 (get s16 5) (~~~(get s16 6)) true).2 = _
    rw [(show get s16 5 = addr a.payloadHash.w0 from val15),(show get s16 6 = addr a.terminalHash.w0 from val16)]
    exact compareNE (readPayloadHash0 he).bound (readTerminalHash0 he ht).bound
  have step17 := single ha.1 H17.mem.loaded H17.running H17.pc (by unfold lengthOf;decide)
    (.bCond .NE 268) rfl rfl rfl (condBranch e.prog s17 _ 268 _ cond17) (Event.mk.injEq .. |>.mpr ⟨H17.pc,H17.sp,rfl,rfl⟩)
  refine thenRun step14 (thenRun step15 (thenRun step16 (thenRun step17 (?_))))
  by_cases no17 : a.payloadHash.w0 ≠ a.terminalHash.w0
  · rw [ite_eq_left no17] at ok
    rw [ite_eq_left no17,decide_eq_true no17]
    exact finishBad ha _ (H17.jump 268 rfl) (show Post m a 47 s14.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right no17] at ok
  rw [ite_eq_right no17,decide_eq_false no17]
  exact stageFirst1 ha he ht hp _ H17.follow mem v0 v1 v2 v3 v4 ok

private theorem stageParentPresent {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a) (ht : a.terminal ≠ 0)
    (s13 : State) (H13 : Ready e a 13 s13) (mem : s13.mem.read8 = m)
    (v0 : get s13 0 = addr a.block)
    (v1 : get s13 1 = addr a.terminal)
    (v2 : get s13 2 = addr a.parent)
    (v3 : get s13 3 = addr a.config)
    (v4 : get s13 4 = addr (payload a))
    (ok : Post m a (resultParentPresent a) m) : Runs e m a s13 (pathParentPresent e a) := by
  unfold pathParentPresent
  unfold resultParentPresent at ok
  have step13 := single ha.1 H13.mem.loaded H13.running H13.pc (by unfold lengthOf;decide)
    (.cbz .W64 false (r 2) 284) rfl rfl rfl (ifZero e.prog s13 2 284 (show get s13 2 = addr a.parent from v2) (parentBound he)) (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  refine thenRun step13 (?_)
  by_cases hp : a.parent = 0
  · rw [ite_eq_left hp] at ok
    rw [ite_eq_left hp,decide_eq_true hp]
    exact finishBad ha _ (H13.jump 284 rfl) (show Post m a 47 s13.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right hp] at ok
  rw [ite_eq_right hp,decide_eq_false hp]
  exact stageFirst0 ha he ht hp _ H13.follow mem v0 v1 v2 v3 v4 ok

private theorem stageBlockPresent {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s12 : State) (H12 : Ready e a 12 s12) (mem : s12.mem.read8 = m)
    (v0 : get s12 0 = addr a.block)
    (v1 : get s12 1 = addr a.terminal)
    (v2 : get s12 2 = addr a.parent)
    (v3 : get s12 3 = addr a.config)
    (v4 : get s12 4 = addr (payload a))
    (ok : Post m a (resultBlockPresent a) m) : Runs e m a s12 (pathBlockPresent e a) := by
  unfold pathBlockPresent
  unfold resultBlockPresent at ok
  have step12 := single ha.1 H12.mem.loaded H12.running H12.pc (by unfold lengthOf;decide)
    (.cbz .W64 false (r 1) 288) rfl rfl rfl (ifZero e.prog s12 1 288 (show get s12 1 = addr a.terminal from v1) (terminalBound he)) (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  refine thenRun step12 (?_)
  by_cases ht : a.terminal = 0
  · rw [ite_eq_left ht] at ok
    rw [ite_eq_left ht,decide_eq_true ht]
    exact finishBad ha _ (H12.jump 288 rfl) (show Post m a 47 s12.mem.read8 by rw [mem];exact ok)
  rw [ite_eq_right ht] at ok
  rw [ite_eq_right ht,decide_eq_false ht]
  exact stageParentPresent ha he ht _ H12.follow mem v0 v1 v2 v3 v4 ok

private theorem stageHash3 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s10 : State) (H10 : Ready e a 10 s10) (mem : s10.mem.read8 = m)
    (v0 : get s10 0 = addr a.block)
    (v1 : get s10 1 = addr a.terminal)
    (v2 : get s10 2 = addr a.parent)
    (v3 : get s10 3 = addr a.config)
    (v4 : get s10 4 = addr (payload a))
    (ok : Post m a (resultHash3 a) m) : Runs e m a s10 (pathHash3 e a) := by
  unfold pathHash3
  unfold resultHash3 at ok
  let s11 := (put s10 5 (addr (u64At s10.mem.read8 (a.config+1008)))).advancePC
  obtain ⟨step10,H11⟩ := readStep ha (s := s10) H10 5 3 1008 (a.config+1008) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s10 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readOverrideHash3 he).permit
  have val11 : get s11 5 = addr a.overrideHash.w3 := by
    rw [show get s11 5 = addr (u64At s10.mem.read8 (a.config+1008)) from rfl,
      show s10.mem.read8 = m from mem,(readOverrideHash3 he).value]
  have step11 := single ha.1 H11.mem.loaded H11.running H11.pc (by unfold lengthOf;decide)
    (.cbz .W64 true (r 5) 300) rfl rfl rfl (ifNonzero e.prog s11 5 300 (show get s11 5 = addr a.overrideHash.w3 from val11) (readOverrideHash3 he).bound) (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  refine thenRun step10 (thenRun step11 (?_))
  by_cases no11 : a.overrideHash.w3 ≠ 0
  · rw [ite_eq_left no11] at ok
    rw [ite_eq_left no11,decide_eq_true no11]
    exact stageActivation ha he _ (H11.jump 300 rfl) mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no11] at ok
  rw [ite_eq_right no11,decide_eq_false no11]
  exact stageBlockPresent ha he _ H11.follow mem v0 v1 v2 v3 v4 ok

private theorem stageHash2 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s8 : State) (H8 : Ready e a 8 s8) (mem : s8.mem.read8 = m)
    (v0 : get s8 0 = addr a.block)
    (v1 : get s8 1 = addr a.terminal)
    (v2 : get s8 2 = addr a.parent)
    (v3 : get s8 3 = addr a.config)
    (v4 : get s8 4 = addr (payload a))
    (ok : Post m a (resultHash2 a) m) : Runs e m a s8 (pathHash2 e a) := by
  unfold pathHash2
  unfold resultHash2 at ok
  let s9 := (put s8 5 (addr (u64At s8.mem.read8 (a.config+1000)))).advancePC
  obtain ⟨step8,H9⟩ := readStep ha (s := s8) H8 5 3 1000 (a.config+1000) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s8 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readOverrideHash2 he).permit
  have val9 : get s9 5 = addr a.overrideHash.w2 := by
    rw [show get s9 5 = addr (u64At s8.mem.read8 (a.config+1000)) from rfl,
      show s8.mem.read8 = m from mem,(readOverrideHash2 he).value]
  have step9 := single ha.1 H9.mem.loaded H9.running H9.pc (by unfold lengthOf;decide)
    (.cbz .W64 true (r 5) 308) rfl rfl rfl (ifNonzero e.prog s9 5 308 (show get s9 5 = addr a.overrideHash.w2 from val9) (readOverrideHash2 he).bound) (Event.mk.injEq .. |>.mpr ⟨H9.pc,H9.sp,rfl,rfl⟩)
  refine thenRun step8 (thenRun step9 (?_))
  by_cases no9 : a.overrideHash.w2 ≠ 0
  · rw [ite_eq_left no9] at ok
    rw [ite_eq_left no9,decide_eq_true no9]
    exact stageActivation ha he _ (H9.jump 308 rfl) mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no9] at ok
  rw [ite_eq_right no9,decide_eq_false no9]
  exact stageHash3 ha he _ H9.follow mem v0 v1 v2 v3 v4 ok

private theorem stageHash1 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s6 : State) (H6 : Ready e a 6 s6) (mem : s6.mem.read8 = m)
    (v0 : get s6 0 = addr a.block)
    (v1 : get s6 1 = addr a.terminal)
    (v2 : get s6 2 = addr a.parent)
    (v3 : get s6 3 = addr a.config)
    (v4 : get s6 4 = addr (payload a))
    (ok : Post m a (resultHash1 a) m) : Runs e m a s6 (pathHash1 e a) := by
  unfold pathHash1
  unfold resultHash1 at ok
  let s7 := (put s6 5 (addr (u64At s6.mem.read8 (a.config+992)))).advancePC
  obtain ⟨step6,H7⟩ := readStep ha (s := s6) H6 5 3 992 (a.config+992) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s6 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readOverrideHash1 he).permit
  have val7 : get s7 5 = addr a.overrideHash.w1 := by
    rw [show get s7 5 = addr (u64At s6.mem.read8 (a.config+992)) from rfl,
      show s6.mem.read8 = m from mem,(readOverrideHash1 he).value]
  have step7 := single ha.1 H7.mem.loaded H7.running H7.pc (by unfold lengthOf;decide)
    (.cbz .W64 true (r 5) 316) rfl rfl rfl (ifNonzero e.prog s7 5 316 (show get s7 5 = addr a.overrideHash.w1 from val7) (readOverrideHash1 he).bound) (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩)
  refine thenRun step6 (thenRun step7 (?_))
  by_cases no7 : a.overrideHash.w1 ≠ 0
  · rw [ite_eq_left no7] at ok
    rw [ite_eq_left no7,decide_eq_true no7]
    exact stageActivation ha he _ (H7.jump 316 rfl) mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no7] at ok
  rw [ite_eq_right no7,decide_eq_false no7]
  exact stageHash2 ha he _ H7.follow mem v0 v1 v2 v3 v4 ok

private theorem stageHash0 {e : Env} {a : Args} {m : Lantern.Reference.Memory}
    (ha : admitted e m a) (he : Entry m a)
    (s4 : State) (H4 : Ready e a 4 s4) (mem : s4.mem.read8 = m)
    (v0 : get s4 0 = addr a.block)
    (v1 : get s4 1 = addr a.terminal)
    (v2 : get s4 2 = addr a.parent)
    (v3 : get s4 3 = addr a.config)
    (v4 : get s4 4 = addr (payload a))
    (ok : Post m a (resultHash0 a) m) : Runs e m a s4 (pathHash0 e a) := by
  unfold pathHash0
  unfold resultHash0 at ok
  let s5 := (put s4 5 (addr (u64At s4.mem.read8 (a.config+984)))).advancePC
  obtain ⟨step4,H5⟩ := readStep ha (s := s4) H4 5 3 984 (a.config+984) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s4 3 = addr a.config from v3),← BitVec.ofNat_add] <;> rfl)
    (readOverrideHash0 he).permit
  have val5 : get s5 5 = addr a.overrideHash.w0 := by
    rw [show get s5 5 = addr (u64At s4.mem.read8 (a.config+984)) from rfl,
      show s4.mem.read8 = m from mem,(readOverrideHash0 he).value]
  have step5 := single ha.1 H5.mem.loaded H5.running H5.pc (by unfold lengthOf;decide)
    (.cbz .W64 true (r 5) 324) rfl rfl rfl (ifNonzero e.prog s5 5 324 (show get s5 5 = addr a.overrideHash.w0 from val5) (readOverrideHash0 he).bound) (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩)
  refine thenRun step4 (thenRun step5 (?_))
  by_cases no5 : a.overrideHash.w0 ≠ 0
  · rw [ite_eq_left no5] at ok
    rw [ite_eq_left no5,decide_eq_true no5]
    exact stageActivation ha he _ (H5.jump 324 rfl) mem v0 v1 v2 v3 v4 ok
  rw [ite_eq_right no5] at ok
  rw [ite_eq_right no5,decide_eq_false no5]
  exact stageHash1 ha he _ H5.follow mem v0 v1 v2 v3 v4 ok

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have mem : s0.mem.read8 = m := funext ha.2.memory

  have v0 : get s0 0 = addr a.block := ha.2.argRegs 0 (by simp [argsList])
  have v1 : get s0 1 = addr a.terminal := ha.2.argRegs 1 (by simp [argsList])
  have v2 : get s0 2 = addr a.parent := ha.2.argRegs 2 (by simp [argsList])
  have v3 : get s0 3 = addr a.config := ha.2.argRegs 3 (by simp [argsList])
  have H0 : Ready e a 0 s0 := by
    refine ⟨?_,ha.2.running,⟨ha.2.loaded,fun _ => rfl,fun _ h => h⟩,rfl,rfl,fun _ _ _ => rfl⟩
    unfold s0 pcAt;rw [ha.2.pc,ha.1.offset]

  unfold footprint pathStart
  let s1 := (put s0 4 (addr (u64At s0.mem.read8 (a.block+88)))).advancePC
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 4 0 88 (a.block+88) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s0 0 = addr a.block from v0),← BitVec.ofNat_add] <;> rfl)
    (readBodyOff he).permit
  have val1 : get s1 4 = addr a.bodyOff := by
    rw [show get s1 4 = addr (u64At s0.mem.read8 (a.block+88)) from rfl,
      show s0.mem.read8 = m from mem,(readBodyOff he).value]
  let s2 := (put s1 4 (addr (body a))).advancePC
  have step1 : Fragment e s1 s2 (quiet e 1) :=
    single ha.1 H1.mem.loaded H1.running H1.pc (by unfold lengthOf;decide)
    (add 4 4 0 0) rfl rfl rfl (by
      rw [lantern_seen_size.addStep _ _ _ _ _ _ (by decide)]
      change (put s1 4 (get s1 4 + (get s1 0 <<< 0))).advancePC = _
      rw [BitVec.shiftLeft_zero,(show get s1 4 = addr a.bodyOff from val1),(show get s1 0 = addr a.block from v0),← BitVec.ofNat_add, Nat.add_comm a.bodyOff]; rfl) (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,rfl,rfl⟩)
  have H2 : Ready e a 2 s2 := H1.setReg 4 (addr (body a)) (by decide)
  let s3 := (put s2 5 (addr (u64At s2.mem.read8 (body a + payloadField a.preset)))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 5 4 (payloadField a.preset) (body a + payloadField a.preset) (by decide)
    (by unfold lengthOf;decide) rfl (by rw [(show get s2 4 = addr (body a) from rfl),← BitVec.ofNat_add] <;> rfl)
    (readPayloadOff he).permit
  have val3 : get s3 5 = addr a.payloadOff := by
    rw [show get s3 5 = addr (u64At s2.mem.read8 (body a + payloadField a.preset)) from rfl,
      show s2.mem.read8 = m from mem,(readPayloadOff he).value]
  let s4 := (put s3 4 (addr (payload a))).advancePC
  have step3 : Fragment e s3 s4 (quiet e 3) :=
    single ha.1 H3.mem.loaded H3.running H3.pc (by unfold lengthOf;decide)
    (add 4 4 5 0) rfl rfl rfl (by
      rw [lantern_seen_size.addStep _ _ _ _ _ _ (by decide)]
      change (put s3 4 (get s3 4 + (get s3 5 <<< 0))).advancePC = _
      rw [BitVec.shiftLeft_zero,(show get s3 4 = addr (body a) from rfl),(show get s3 5 = addr a.payloadOff from val3),← BitVec.ofNat_add]; rfl) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  have H4 : Ready e a 4 s4 := H3.setReg 4 (addr (payload a)) (by decide)
  exact thenRun step0 (thenRun step1 (thenRun step2 (thenRun step3 (stageHash0 ha he _ H4 mem v0 v1 v2 v3 rfl (post m a)))))

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,n,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact hd _ (List.mem_range.mp hj)
  · exact hd _ (List.mem_range.mp hj)

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he ha
  have hs := safety e m a he
  have runOK := execution e m a he ha
  generalize footprint e m a = l at hs runOK
  obtain ⟨t,walk,retOk,out,frame⟩ := runOK
  refine ⟨⟨t, project e t l, l, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl,rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨out, fun q hq => Or.inl (access (e := e) he hs true q hq),
    fun q hq => Or.inl (access (e := e) he hs false q hq), fun q hq _ _ => frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  simp only [footprint,pathBad,pathOk,pathOverride3,pathOverride2,pathOverride1,pathOverride0,pathActivation,pathPrior0,pathPrior1,pathPrior2,pathPrior3,pathReached0,pathReached1,pathReached2,pathReached3,pathSecond3,pathSecond2,pathSecond1,pathSecond0,pathFirst3,pathFirst2,pathFirst1,pathFirst0,pathParentPresent,pathBlockPresent,pathHash3,pathHash2,pathHash1,pathHash0,pathStart,readLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]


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

abbrev ControlTrace := Lantern.Reference.ValidateMergeBlock.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args :=
  ⟨.minimal,0x2000000,0,0,0x2011000,1160,104,512,0,0,zero,zero,zero,zero,zero,zero,zero,zero⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimal).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p = 0x2000058 then 104 else if p = 0x20001f1 then 2 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 436 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (RegFile.empty.write 0 (addr sampleArgs.block)).write 3 (addr sampleArgs.config)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 436
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 436 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 436),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 436 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 436 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 436))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have ent : Entry (sampleMem).read8 sampleArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (intro h; exact (h rfl).elim)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ent, ?_⟩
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
      exact hq.elim
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change Readable sampleArgs q at hq
      simp only [Readable, sampleArgs, Within, ne_eq, not_true_eq_false, false_and, or_false] at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq; exact hq.elim

end Lantern.Proofs.ARM64.lantern_validate_merge_block

namespace Lantern.ARM64.lantern_validate_merge_block

abbrev machine := Lantern.Proofs.ARM64.lantern_validate_merge_block.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_validate_merge_block.stepBound

theorem equal : Lantern.Reference.ValidateMergeBlock.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_validate_merge_block.equal

theorem publicTrace : Lantern.Reference.ValidateMergeBlock.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_validate_merge_block.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.ValidateMergeBlock.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_validate_merge_block.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_validate_merge_block.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_validate_merge_block.controlTrace

end Lantern.ARM64.lantern_validate_merge_block
