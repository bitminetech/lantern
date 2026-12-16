import LanternProofs.ARM64.lantern_seen_size.TailOps
import LanternProofs.ARM64.lantern_store_size.Execution
import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.StorePayloadStatus
import LanternModels.ARM64.lantern_store_payload_statusImage
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.Proofs.ARM64.lantern_store_payload_status

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.StorePayloadStatus
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

private abbrev contract := spec


abbrev stepBound (_m : Lantern.Reference.Memory) (a : Args) := 20*a.size+32

def words (p : Shape) := match p with
  | .mainnet => lantern_store_payload_status.words0
  | .mainnetG => lantern_store_payload_status.words0
  | .minimal => lantern_store_payload_status.words1
  | .minimalG => lantern_store_payload_status.words1

private abbrev field (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)


private abbrev nodeAddr (dst src : Nat) : Instr := .dataProc3 .W64 .MADD (r dst) (r src) (r 8) (r 7)
private abbrev publish (src : Reg) (base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 src (.Offset (r base) off)
private abbrev testLast (i : Nat) : Instr := .addSubImm .W64 .ADDS .xzr (r i) 1 false
private abbrev cmpN (i : Nat) (n : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr (r i) n false
private abbrev cmpSize : Instr := regOp .SUBS .xzr (r 4) (r 6)

def instrs (p : Shape) : Array Instr :=
  #[field 4 1 0, field 5 2 0, field 6 0 272, cmpSize, .bCond .CS 176,
    field 7 0 264, regOp .ADD (r 7) (r 0) (r 7), movZ 8 (BitVec.ofNat 16 p.bytes),
    nodeAddr 9 4, field 10 9 208, cmpN 10 2, .bCond .NE 136,
    cmpN 5 0, .bCond .EQ 92, cmpN 5 1, .bCond .NE 120,
    movZ 10 1, publish (r 10) 9 208, immOp .ADD 4 4 1,
    cmpSize, .bCond .CS 100, nodeAddr 9 4, field 10 9 264, testLast 10, .bCond .EQ 40,
    nodeAddr 11 10, field 11 11 208, cmpN 11 1, .bCond .NE 24,
    field 11 9 208, cmpN 11 2, .bCond .NE 12,
    movZ 11 1, publish (r 11) 9 208, immOp .ADD 4 4 1, .b (-64),
    movZ 10 0, publish (r 10) 9 208, field 4 9 264, testLast 4, .bCond .EQ 20,
    nodeAddr 9 4, field 11 9 208, cmpN 11 2, .bCond .EQ (-28),
    publish .xzr 3 0, movZ 0 0, retInst, movZ 9 33, publish (r 9) 3 0, movZ 0 0, retInst]

theorem decoded (p : Shape) (i : Fin 52) : decode (words p)[i.val]! = some (instrs p)[i.val]! := by
  cases p <;> decide +revert

def program (e : Env) (p : Shape) : Program := .ofWords e.base (words p).toList

structure Image (e : Env) (p : Shape) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 208
  prog : e.prog = program e p
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e a.shape ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 52} (pc : s.pc = pcAt e i.val) :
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

private theorem codeAfterStore {e : Env} {p : Shape} (h : Image e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 208 := by
    rw [h.prog, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 208 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 52}
    {p : Shape} (hi : Image e p) (hc : e.prog.CodeLoaded s.mem) (hr : s.status = .Running)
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
  loaded : e.prog.CodeLoaded s.mem
  perm : ∀ q, s.mem.perm q = e.state.mem.perm q
  lazyFree : ∀ q, e.state.mem.isLazyFree q = false → s.mem.isLazyFree q = false
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  right : get s 0 = addr a.store
  out : get s 3 = addr a.out
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k

def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i, e.state.sp, [], none⟩



def writeLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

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

private theorem condCC (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x < y) := by
  change (!(AddWithCarry64 x (~~~y) true).2.c) = _
  rw [subC]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def, Nat.not_le]

private theorem condEQ (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, subZ]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega



def readLog (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i,e.state.sp,[⟨false,addr p,8⟩],none⟩

def plan (e : Env) (a : Args) : Schedule (List Event) where
  done := writeLog e 45 a.out :: quiet e 46 :: quiet e 47 :: []
  unknown := quiet e 48 :: writeLog e 49 a.out :: quiet e 50 :: quiet e 51 :: []
  beginLog rest := readLog e 0 a.node :: readLog e 1 a.slot :: readLog e 2 (a.store+272) :: quiet e 3 :: quiet e 4 :: rest
  checkRow i rest := readLog e 5 (a.store+264) :: quiet e 6 :: quiet e 7 :: quiet e 8 :: readLog e 9 (cell a i) :: quiet e 10 :: quiet e 11 :: rest
  question rest := quiet e 12 :: quiet e 13 :: rest
  other rest := quiet e 14 :: quiet e 15 :: rest
  valid rest := quiet e 36 :: rest
  invalid i rest := quiet e 16 :: writeLog e 17 (cell a i) :: quiet e 18 :: rest
  loop rest := quiet e 19 :: quiet e 20 :: rest
  edge i rest := quiet e 21 :: readLog e 22 (row a i+264) :: quiet e 23 :: quiet e 24 :: rest
  parentStatus i rest := quiet e 25 :: readLog e 26 (cell a i) :: quiet e 27 :: quiet e 28 :: rest
  ownStatus i rest := readLog e 29 (cell a i) :: quiet e 30 :: quiet e 31 :: rest
  mark i rest := quiet e 32 :: writeLog e 33 (cell a i) :: rest
  again rest := quiet e 34 :: quiet e 35 :: rest
  ascend i rest := writeLog e 37 (cell a i) :: readLog e 38 (row a i+264) :: quiet e 39 :: quiet e 40 :: rest
  ancestor i rest := quiet e 41 :: readLog e 42 (cell a i) :: quiet e 43 :: quiet e 44 :: rest

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := (plan e a).path m a


private theorem withinWord {p j : Nat} (h : Fits p 8) (hj : j < 8) :
    Within p 8 (addr p + addr j) := addr_within_sub h (by decide : 0+8 ≤ 8) hj

private def Allowed (a : Args) (x : DataAccess) : Prop :=
  ∀ j : Nat, j < x.bytes → if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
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


private theorem Safe.out {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) :
    Safe e a (writeLog e k a.out :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inl (addr_within_sub he.outFits (by decide : 0+8 ≤ 8) hj)

private theorem Safe.node {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) :
    Safe e a (readLog e k a.node :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 0+8 ≤ 8) hj))

private theorem Safe.slot {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) :
    Safe e a (readLog e k a.slot :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 0+8 ≤ 8) hj))

private theorem Safe.store {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) (d : Nat) (fit : d+8 ≤ a.extent) :
    Safe e a (readLog e k (a.store+d) :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inl (addr_within_sub he.storeFit fit hj)

private theorem Safe.change {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) (i : Nat) (live : i < a.size) :
    Safe e a (writeLog e k (cell a i) :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  exact Or.inr ⟨i,live,withinWord (cellFit he live) hj⟩

private theorem Safe.status {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) (i : Nat) (live : i < a.size) :
    Safe e a (readLog e k (cell a i) :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  apply Or.inl
  change Within a.store a.extent (addr (a.store+offset a i+208) + addr j)
  rw [Nat.add_assoc]
  exact addr_within_sub he.storeFit (by have := bounds he live;omega) hj

private theorem Safe.parent {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) {m : Lantern.Reference.Memory} (he : Entry m a) (k : Nat) (i : Nat) (live : i < a.size) :
    Safe e a (readLog e k (row a i+264) :: l) (fuel+1) := by
  refine h.add k _ (fun x hx => ?_)
  obtain rfl := List.mem_singleton.mp hx
  intro j hj
  change j < 8 at hj
  apply Or.inl
  change Within a.store a.extent (addr (a.store+offset a i+264) + addr j)
  rw [Nat.add_assoc]
  exact addr_within_sub he.storeFit (by have := bounds he live;omega) hj
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩



theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have room := he.room
  unfold offset start at room
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  refine Schedule.Rules.safe (t := plan e a) (P := Safe e a) ?_ he
  constructor
  · exact fun h => h.raise
  · exact (((nil.skip 47).skip 46).out he 45).raise (by omega)
  · exact ((((nil.skip 51).skip 50).out he 49).skip 48).raise (by omega)
  · intro x n tail
    exact (((((tail.skip 4).skip 3).store he 2 272 (by omega)).slot he 1).node he 0).raise (by omega)
  · intro x n tail i live
    exact (((((((tail.skip 11).skip 10).status he 9 i live).skip 8).skip 7).skip 6).store he 5 264 (by omega)).raise (by omega)
  · intro x n tail
    exact ((tail.skip 13).skip 12).raise (by omega)
  · intro x n tail
    exact ((tail.skip 15).skip 14).raise (by omega)
  · intro x n tail
    exact (tail.skip 36).raise (by omega)
  · intro x n tail i live
    exact (((tail.skip 18).change he 17 i live).skip 16).raise (by omega)
  · intro x n tail
    exact ((tail.skip 20).skip 19).raise (by omega)
  · intro x n tail i live
    exact ((((tail.skip 24).skip 23).parent he 22 i live).skip 21).raise (by omega)
  · intro x n tail i live
    exact ((((tail.skip 28).skip 27).status he 26 i live).skip 25).raise (by omega)
  · intro x n tail i live
    exact (((tail.skip 31).skip 30).status he 29 i live).raise (by omega)
  · intro x n tail i live
    exact ((tail.change he 33 i live).skip 32).raise (by omega)
  · intro x n tail
    exact ((tail.skip 35).skip 34).raise (by omega)
  · intro x n tail i live
    exact ((((tail.skip 40).skip 39).parent he 38 i live).change he 37 i live).raise (by omega)
  · intro x n tail i live
    exact ((((tail.skip 44).skip 43).status he 42 i live).skip 41).raise (by omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact hs.accesses _ hx j (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  apply Schedule.same he hm
  simp only [plan,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]


private theorem Ready.readable {e : Env} {a : Args} {s : State} {i : Nat} (h : Ready e a i s)
    (q : BitVec 64) (ok : e.state.mem.canRead q 1 = true) : s.mem.canRead q 1 = true := by
  simp [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,h.perm] at ok ⊢
  exact ⟨ok.1,h.lazyFree q ok.2⟩

private theorem readMem (s : State) (p : Nat) :
    s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt ..)]

private theorem readStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst base off p : Nat) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 3)
    (hi : i < 52) (op : (instrs a.shape)[i]! = field dst base (addr off))
    (loc : get s base + addr off = addr p)
    (permit : ∀ j : Nat, j < 8 → Readable a (addr p + addr j)) :
    let b := (put s dst (addr (u64At s.mem.read8 p))).advancePC
    Fragment e s b (readLog e i p) ∧ Ready e a (i+1) b := by
  intro b
  have perm : s.mem.canRead (get s base + addr off) 8 = true := by
    rw [loc]
    exact canRead8_of_canRead1 _ _ (fun j hj => h.readable _ (ha.2.readPerm _ (permit j hj)))
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals simp only [op]
    · rfl
    · rfl
    · rw [loadField _ _ _ _ _ perm,loc,readMem]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.loaded,h.perm,h.lazyFree,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]

private theorem logicalStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} {i : Nat} (h : Ready e a i s)
    (dst : Nat) (v : BitVec 64) (small : dst < 18 ∧ dst ≠ 0 ∧ dst ≠ 3)
    (hi : i < 52) (op : Instr) (hw : (instrs a.shape)[i]! = op)
    (heval : e.prog.evalInst op s = (put s dst v).advancePC)
    (hQuiet : event op s = quiet e i) (hx : isReturn op = false) (hy : isCall op = false) :
    let b := (put s dst v).advancePC
    Fragment e s b (quiet e i) ∧ Ready e a (i+1) b := by
  intro b
  constructor
  · apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals simp only [hw]
    · exact hx
    · exact hy
    · exact heval
    · exact hQuiet
  · refine ⟨advancePcAt (s := put s dst _) h.pc,h.running,h.loaded,h.perm,h.lazyFree,h.sp,h.fp,?_,?_,?_⟩
    · simp only [b,getNext,getPutOther _ _ _ _ (show 0#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.right]
    · simp only [b,getNext,getPutOther _ _ _ _ (show 3#5 ≠ BitVec.ofNat 5 dst by
        intro eq;have h := congrArg BitVec.toNat eq;simp only [BitVec.toNat_ofNat] at h;omega),h.out]
    · intro j lo up
      simp only [b,getNext,getPutOther _ _ _ _ (apartReg lo up (show dst < 18 by omega)),h.saved j lo up]



private theorem Ready.jump {e : Env} {a : Args} {i j : Nat} {s : State}
    (h : Ready e a i s) (off : BitVec 64) (hoff : addr (4*i) + off = addr (4*j)) :
    Ready e a j (s.setPC (s.pc + off)) :=
  ⟨pcForward h.pc off hoff,h.running,h.loaded,h.perm,h.lazyFree,h.sp,h.fp,h.right,h.out,h.saved⟩

private theorem Ready.follow {e : Env} {a : Args} {i : Nat} {s : State}
    (h : Ready e a i s) : Ready e a (i+1) s.advancePC :=
  ⟨advancePcAt h.pc,h.running,h.loaded,h.perm,h.lazyFree,h.sp,h.fp,h.right,h.out,h.saved⟩

private theorem Ready.flags {e : Env} {a : Args} {i : Nat} {s : State} (h : Ready e a i s)
    (p : PState) : Ready e a (i+1) (s.setPState p).advancePC :=
  ⟨advancePcAt (s := s.setPState p) h.pc,h.running,h.loaded,h.perm,h.lazyFree,h.sp,h.fp,h.right,h.out,h.saved⟩


private theorem storeStep (p : Program) (s : State) (src : Reg) (base : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s base + off) 8 = true) :
    p.evalInst (publish src base off) s =
      (s.setMem (s.mem.write64 (get s base + off) (s.readReg64 src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, publish, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem emit {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {b : State} (loaded : e.prog.CodeLoaded b.mem) (run : b.status = .Running) (sp : b.sp = e.state.sp)
    (k : Nat) (src : Reg) (base off p n : Nat) (small : k < 52) (pc : b.pc = pcAt e k)
    (op : (instrs a.shape)[k]! = publish src base (addr off)) (ptr : get b base + addr off = addr p)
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
  · apply one (i := ⟨k,small⟩) ha.1 loaded run pc
    all_goals simp only [op]
    · rfl
    · rfl
    · exact store
    · exact Event.mk.injEq .. |>.mpr ⟨pc,sp,congrArg (fun p => [DataAccess.mk true p 8]) ptr,rfl⟩
  · exact ⟨bound,(readLE_write64 b.mem p (addr n) hf).trans (Nat.mod_eq_of_lt bound)⟩
  · exact read8_write64_outside _ _ hf _



private theorem storeNext {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    {s : State} {k : Nat} (h : Ready e a k s) (src : Reg) (base off p n : Nat) (small : k < 52)
    (op : (instrs a.shape)[k]! = publish src base (addr off))
    (ptr : get s base + addr off = addr p)
    (val : s.readReg64 src = addr n) (bound : n < 2^64) (fit : Fits p 8)
    (allow : ∀ q, Within p 8 q → Writable a q) :
    ∃ t, Fragment e s t (writeLog e k p) ∧ Ready e a (k+1) t ∧
      Write s.mem.read8 p n t.mem.read8 ∧ ∀ j, get t j = get s j := by
  have perm (q) (hw : Writable a q) : s.mem.canWrite q 1 = true := by
    simpa [Arm64.Memory.canWrite,Arm64.Memory.allPerm,h.perm] using (ha.2.writePerm q hw).2
  obtain ⟨st,loaded,w⟩ := emit ha (b := s) h.loaded h.running h.sp k src base off p n
    small h.pc op ptr val bound fit perm allow
  let t := (s.setMem (s.mem.write64 (addr p) (addr n))).advancePC
  refine ⟨t,st,⟨advancePcAt (s := s.setMem _) h.pc,h.running,loaded,?_,?_,h.sp,h.fp,h.right,h.out,h.saved⟩,
    w,fun _ => rfl⟩
  · intro q
    exact (perm_write64 _ _ _ _).trans (h.perm q)
  · intro q hq
    exact isLazyFree_write64_false _ _ _ _ (h.lazyFree q hq)

private theorem cmpNStep (p : Program) (s : State) (i : Nat) (n : BitVec 12) :
    p.evalInst (cmpN i n) s = (s.setPState (AddWithCarry64 (get s i)
      (~~~(n.zeroExtend 64)) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,cmpN,evalAddSub,State.readReg,State.writeReg,State.writeReg64]

private theorem condNE (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds,subZ]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem lastEQ (x : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x 1#64 false).2 = decide (x = -1#64) := by
  simp only [ConditionHolds,AddWithCarry64]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

private theorem eqNum (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    addr x = addr y ↔ x = y := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem rowAddr (a : Args) (i : Nat) :
    addr (a.store + start) + addr i * addr a.shape.bytes = addr (row a i) := by
  rw [shapeBytes,← BitVec.ofNat_mul,← BitVec.ofNat_add,row,offset,Nat.add_assoc]


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args}

private theorem lastEqNum (x : Nat) (lt : x < 2^64) : addr x = -1#64 ↔ x = missing := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  rfl

private theorem parentBound (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :
    parent m a i < 2^64 := by
  unfold parent
  split
  · exact SeenSize.u64At_lt ..
  · decide

private theorem finish (he : Entry m a) (ha : admitted e m a)
    {s45 : State} (H45 : Ready e a 45 s45)
    (mem : Realizes m a (ref m a) s45.mem.read8) (v : verdict m a = 0) :
    Runs e m a s45 (plan e a).done := by
  obtain ⟨s46,step45,P46,w,keep⟩ := storeNext ha H45 .xzr 3 0 a.out (verdict m a)
    (by decide) rfl ((BitVec.add_zero _).trans H45.out) (by rw [v];rfl)
    (by rw [v];decide) he.outFits (fun _ h => Or.inl h)
  let c := s46
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 47 := advancePcAt (s := put c 0 0) P46.pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get s46 k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact P46.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨47,by decide⟩) ha.1 P46.loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) P46.running
    fetched (by rfl) (by rw [last]; exact P46.running)
  have obs : e.mkEvent retInst d = quiet e 47 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,P46.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 46) :=
    one (s := c) (i := ⟨46,by decide⟩) ha.1 P46.loaded P46.running P46.pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨P46.pc,P46.sp,rfl,rfl⟩)
  refine ⟨f,step45 _ _ (third _ _ done),⟨⟨⟨rfl,P46.sp,?_,?_⟩,P46.fp⟩,P46.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact P46.perm
  · exact P46.lazyFree
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact close he mem w


private theorem unknown (he : Entry m a) (ha : admitted e m a)
    {s48 : State} (H48 : Ready e a 48 s48)
    (mem : Realizes m a (ref m a) s48.mem.read8) (v : verdict m a = 33) :
    Runs e m a s48 (plan e a).unknown := by
  let s49 := (put s48 9 (addr 33)).advancePC
  obtain ⟨step48,H49⟩ := logicalStep ha (s := s48) H48 9 (addr 33)
    (by decide) (by decide) (movZ 9 33) rfl (movZStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨s50,step49,P50,w,keep⟩ := storeNext ha (s := s49) H49 (r 9) 3 0 a.out (verdict m a)
    (by decide) rfl ((BitVec.add_zero _).trans H49.out) (by
      change get s49 9 = _
      rw [v];simp only [s49,getNext,getPutSame _ 9 _ (by decide)])
    (by rw [v];decide) he.outFits (fun _ h => Or.inl h)
  let c := s50
  let d := (put c 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 51 := advancePcAt (s := put c 0 0) P50.pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    have same : get c k = get s50 k := rfl
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),same]
    exact P50.saved k lo up
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have fetched := fetch (s := d) (i := ⟨51,by decide⟩) ha.1 P50.loaded pd
  change _ = some retInst at fetched
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) P50.running
    fetched (by rfl) (by rw [last]; exact P50.running)
  have obs : e.mkEvent retInst d = quiet e 51 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,P50.sp,rfl,rfl⟩
  rw [last,obs] at done

  have third : Fragment e c d (quiet e 50) :=
    one (s := c) (i := ⟨50,by decide⟩) ha.1 P50.loaded P50.running P50.pc rfl rfl
      (movZStep e.prog c 0 0) (Event.mk.injEq .. |>.mpr ⟨P50.pc,P50.sp,rfl,rfl⟩)
  refine ⟨f,step48 _ _ (step49 _ _ (third _ _ done)),⟨⟨⟨rfl,P50.sp,?_,?_⟩,P50.fp⟩,P50.running,?_,?_⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · exact P50.perm
  · exact P50.lazyFree
  · simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    exact close he mem w


private def Validate (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (n i : Nat) (σ : Flags) :=
  ∀ s : State, Ready e a 37 s → Realizes m a σ s.mem.read8 →
    get s 9 = addr (row a i) → get s 7 = addr (a.store+start) → get s 8 = addr a.shape.bytes →
    get s 10 = addr 0 → Runs e m a s ((plan e a).up (parent m a) n i σ)

private theorem upStep (he : Entry m a) (ha : admitted e m a)
    (v : verdict m a = 0) (n i : Nat) (σ : Flags) (live : i < a.size)
    (correct : ref m a = validate (parent m a) (n+1) i σ)
    (go : parent m a i ≠ missing → set σ i 0 (parent m a i) = 2 →
      Validate e m a n (parent m a i) (set σ i 0)) :
    Validate e m a (n+1) i σ := by
  intro s37 H37 mem ptr base strideReg zero
  rw [Schedule.up]
  rw [validate] at correct
  obtain ⟨s38,step37,H38,w37,keep38⟩ := storeNext ha (s := s37) H37 (r 10) 9 208 (cell a i) 0
    (by decide) rfl (by rw [ptr,← BitVec.ofNat_add];rfl) (zero)
    (by decide) (cellFit he live) (fun _ h => Or.inr ⟨i,live,h⟩)
  have mem38 := mem.put he live w37
  obtain ⟨step38,H39⟩ := readStep ha (s := s38) H38 4 9 264 (row a i+264)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, keep38, ptr, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by have := bounds he live;omega : (offset a i+264)+8 ≤ a.extent) hj))
  have val38 : u64At s38.mem.read8 (row a i+264) = parent m a i := mem38.link he live
  rw [val38] at step38 H39
  let s39 := (put s38 4 (addr (parent m a i))).advancePC
  let s40 := (s39.setPState (AddWithCarry64 (addr (parent m a i)) 1#64 false).2).advancePC
  have step39 : Fragment e s39 s40 (quiet e 39) :=
    one (s := s39) (i := ⟨39,by decide⟩) ha.1 H39.loaded H39.running H39.pc
      rfl rfl (by
        change e.prog.evalInst (testLast 4) s39 = _
        change (s39.setPState (AddWithCarry64 (get s39 4) 1#64 false).2).advancePC = _
        simp (config := {decide := true}) only [s39, getNext, getPutSame, getPutOther, getPc, getPS, s40] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H39.pc,H39.sp,rfl,rfl⟩)
  have H40 : Ready e a 40 s40 := H39.flags _
  have step40 : Fragment e s40 (e.prog.evalInst (.bCond .EQ (20)) s40) (quiet e 40) :=
    one (s := s40) (i := ⟨40,by decide⟩) ha.1 H40.loaded H40.running H40.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H40.pc,H40.sp,rfl,rfl⟩)
  have br40 : e.prog.evalInst (.bCond .EQ (20)) s40 =
      if parent m a i = missing then s40.setPC (s40.pc+(20)) else s40.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (addr (parent m a i)) 1#64 false).2 then s40.setPC (s40.pc+(20)) else s40.advancePC) = _
    simp only [lastEQ,decide_eq_true_eq,lastEqNum _ (parentBound m a i)]
  rw [br40] at step40
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_left lost] at correct ⊢
    rw [ite_eq_left (lost)] at step40
    let s45 := s40.setPC (s40.pc+(20))
    have H45 : Ready e a 45 s45 := H40.jump (20) (by decide)
    obtain ⟨f,walk,post⟩ := finish he ha H45 (correct.symm ▸ mem38) v
    exact ⟨f,step37 _ _ (step38 _ _ (step39 _ _ (step40 _ _ (walk)))),post⟩
  rw [ite_eq_right lost] at correct ⊢
  have next := Nat.lt_trans ((he.order i live).resolve_left lost) live
  rw [ite_eq_right (lost)] at step40
  let s41 := s40.advancePC
  have H41 : Ready e a 41 s41 := H40.follow
  let s42 := (put s41 9 (addr (row a (parent m a i)))).advancePC
  obtain ⟨step41,H42⟩ := logicalStep ha (s := s41) H41 9 (addr (row a (parent m a i)))
    (by decide) (by decide) (nodeAddr 9 4) rfl (by
      change (put s41 9 (get s41 7 + get s41 4 * get s41 8)).advancePC = _
      simp (config := {decide := true}) only [s41, s40, s39, getNext, getPutSame, getPutOther, getPc, getPS, keep38, base, strideReg, rowAddr] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H41.pc,H41.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step42,H43⟩ := readStep ha (s := s42) H42 11 9 208 (row a (parent m a i)+208)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s42, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by have := bounds he next;omega : (offset a (parent m a i)+208)+8 ≤ a.extent) hj))
  have val42 : u64At s42.mem.read8 (row a (parent m a i)+208) = set σ i 0 (parent m a i) := mem38.read next
  rw [val42] at step42 H43
  let s43 := (put s42 11 (addr (set σ i 0 (parent m a i)))).advancePC
  let s44 := (s43.setPState (AddWithCarry64 (addr (set σ i 0 (parent m a i))) (~~~(addr 2)) true).2).advancePC
  have step43 : Fragment e s43 s44 (quiet e 43) :=
    one (s := s43) (i := ⟨43,by decide⟩) ha.1 H43.loaded H43.running H43.pc
      rfl rfl (by
        change e.prog.evalInst (cmpN 11 2) s43 = _
        rw [cmpNStep];change (s43.setPState (AddWithCarry64 (get s43 11) (~~~(addr 2)) true).2).advancePC = _
        simp (config := {decide := true}) only [s43, getNext, getPutSame, getPutOther, getPc, getPS, s44] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H43.pc,H43.sp,rfl,rfl⟩)
  have H44 : Ready e a 44 s44 := H43.flags _
  have step44 : Fragment e s44 (e.prog.evalInst (.bCond .EQ (-28)) s44) (quiet e 44) :=
    one (s := s44) (i := ⟨44,by decide⟩) ha.1 H44.loaded H44.running H44.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H44.pc,H44.sp,rfl,rfl⟩)
  have br44 : e.prog.evalInst (.bCond .EQ (-28)) s44 =
      if set σ i 0 (parent m a i) = 2 then s44.setPC (s44.pc+(-28)) else s44.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (addr (set σ i 0 (parent m a i))) (~~~(addr 2)) true).2 then s44.setPC (s44.pc+(-28)) else s44.advancePC) = _
    simp only [condEQ,decide_eq_true_eq,ne_eq,eqNum _ 2 ((mem38.1 _ next).1) (by decide)]
  rw [br44] at step44
  by_cases yes : set σ i 0 (parent m a i) = 2
  case neg =>
    rw [ite_eq_right yes]
    rw [ite_eq_right yes] at step44 correct
    obtain ⟨f,walk,post⟩ := finish he ha H44.follow (correct.symm ▸ mem38) v
    exact ⟨f,step37 _ _ (step38 _ _ (step39 _ _ (step40 _ _ (step41 _ _ (step42 _ _ (step43 _ _ (step44 _ _ (walk)))))))),post⟩
  rw [ite_eq_left yes] at step44 ⊢
  have ready : Ready e a 37 (s44.setPC (s44.pc+(-28))) := H44.jump (-28) (by decide)
  obtain ⟨f,walk,post⟩ := go lost yes _ ready mem38
      (by simp (config := {decide := true}) only [s44, s43, s42, s41, s40, s39, getNext, getPutSame, getPutOther, getPc, getPS, keep38, base, strideReg, zero] <;> rfl)
      (by simp (config := {decide := true}) only [s44, s43, s42, s41, s40, s39, getNext, getPutSame, getPutOther, getPc, getPS, keep38, base, strideReg, zero] <;> rfl)
      (by simp (config := {decide := true}) only [s44, s43, s42, s41, s40, s39, getNext, getPutSame, getPutOther, getPc, getPS, keep38, base, strideReg, zero] <;> rfl)
      (by simp (config := {decide := true}) only [s44, s43, s42, s41, s40, s39, getNext, getPutSame, getPutOther, getPc, getPS, keep38, base, strideReg, zero] <;> rfl)
  exact ⟨f,step37 _ _ (step38 _ _ (step39 _ _ (step40 _ _ (step41 _ _ (step42 _ _ (step43 _ _ (step44 _ _ (walk)))))))),post⟩

private theorem up (he : Entry m a) (ha : admitted e m a)
    (v : verdict m a = 0) (n i : Nat) (σ : Flags) (live : i < a.size) (cap : i < n)
    (correct : ref m a = validate (parent m a) n i σ) : Validate e m a n i σ := by
  induction n generalizing i σ with
  | zero => omega
  | succ n ih =>
    apply upStep he ha v n i σ live correct
    intro edge yes
    have lt := (he.order i live).resolve_left edge
    exact ih _ _ (Nat.lt_trans lt live) (by omega)
      (by rw [correct,validate,ite_eq_right edge,ite_eq_left yes])

private def Down (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (n i : Nat) (σ : Flags) :=
  ∀ s : State, Ready e a 19 s → Realizes m a σ s.mem.read8 →
    get s 4 = addr i → get s 6 = addr a.size → get s 7 = addr (a.store+start) →
    get s 8 = addr a.shape.bytes →
      Runs e m a s ((plan e a).down (parent m a) n i σ)

private theorem nextRow (ha : admitted e m a) (n i : Nat) (σ : Flags)
    (go : Down e m a n (i+1) σ)
    (s34 : State) (H34 : Ready e a 34 s34) (mem : Realizes m a σ s34.mem.read8)
    (idx : get s34 4 = addr i) (count : get s34 6 = addr a.size)
    (base : get s34 7 = addr (a.store+start)) (strideReg : get s34 8 = addr a.shape.bytes) :
    Runs e m a s34 ((plan e a).again ((plan e a).down (parent m a) n (i+1) σ)) := by
  let s35 := (put s34 4 (addr (i+1))).advancePC
  obtain ⟨step34,H35⟩ := logicalStep ha (s := s34) H34 4 (addr (i+1))
    (by decide) (by decide) (immOp .ADD 4 4 1) rfl (by
      rw [lantern_app_store_slot.addOneStep,idx,show addr (i+1) = addr i + addr 1 from BitVec.ofNat_add ..];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H34.pc,H34.sp,rfl,rfl⟩) rfl rfl
  let s19 := s35.setPC (s35.pc+(-64))
  have step35 : Fragment e s35 s19 (quiet e 35) :=
    one (s := s35) (i := ⟨35,by decide⟩) ha.1 H35.loaded H35.running H35.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H35.pc,H35.sp,rfl,rfl⟩)
  have H19 : Ready e a 19 s19 := H35.jump (-64) (by decide)
  obtain ⟨f,walk,post⟩ := go _ H19 mem
      (by simp (config := {decide := true}) only [s35, getNext, getPutSame, getPutOther, getPc, getPS, s19, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s35, getNext, getPutSame, getPutOther, getPc, getPS, s19, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s35, getNext, getPutSame, getPutOther, getPc, getPS, s19, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s35, getNext, getPutSame, getPutOther, getPc, getPS, s19, count, base, strideReg] <;> rfl)
  exact ⟨f,step34 _ _ (step35 _ _ (walk)),post⟩

private theorem downStep (he : Entry m a) (ha : admitted e m a) (n i : Nat)
    (σ : Flags) (live : i < a.size) (go : Down e m a n (i+1) (propagate (parent m a) σ i)) :
    Down e m a (n+1) i σ := by
  intro s19 H19 mem idx count base strideReg
  rw [Schedule.down]
  let s20 := (s19.setPState (AddWithCarry64 (addr (i)) (~~~(addr a.size)) true).2).advancePC
  have step19 : Fragment e s19 s20 (quiet e 19) :=
    one (s := s19) (i := ⟨19,by decide⟩) ha.1 H19.loaded H19.running H19.pc
      rfl rfl (by
        change e.prog.evalInst (cmpSize) s19 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, idx, count, base, strideReg, s20] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
  have H20 : Ready e a 20 s20 := H19.flags _
  have step20 : Fragment e s20 (e.prog.evalInst (.bCond .CS (100)) s20) (quiet e 20) :=
    one (s := s20) (i := ⟨20,by decide⟩) ha.1 H20.loaded H20.running H20.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
  have br20 : e.prog.evalInst (.bCond .CS (100)) s20 =
      if ¬ i < a.size then s20.setPC (s20.pc+(100)) else s20.advancePC := by
    change (if ConditionHolds .CS (AddWithCarry64 (addr (i)) (~~~(addr a.size)) true).2 then s20.setPC (s20.pc+(100)) else s20.advancePC) = _
    simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans live (sizeBound he)),Nat.mod_eq_of_lt (sizeBound he),Nat.not_lt]
  rw [br20] at step20
  rw [ite_eq_right (fun h => h live)] at step20
  let s21 := s20.advancePC
  have H21 : Ready e a 21 s21 := H20.follow
  let s22 := (put s21 9 (addr (row a i))).advancePC
  obtain ⟨step21,H22⟩ := logicalStep ha (s := s21) H21 9 (addr (row a i))
    (by decide) (by decide) (nodeAddr 9 4) rfl (by
      change (put s21 9 (get s21 7 + get s21 4 * get s21 8)).advancePC = _
      simp (config := {decide := true}) only [s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, idx, count, base, strideReg, rowAddr] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step22,H23⟩ := readStep ha (s := s22) H22 10 9 264 (row a i+264)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s22, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by have := bounds he live;omega : (offset a i+264)+8 ≤ a.extent) hj))
  have val22 : u64At s22.mem.read8 (row a i+264) = parent m a i := mem.link he live
  rw [val22] at step22 H23
  let s23 := (put s22 10 (addr (parent m a i))).advancePC
  let s24 := (s23.setPState (AddWithCarry64 (addr (parent m a i)) 1#64 false).2).advancePC
  have step23 : Fragment e s23 s24 (quiet e 23) :=
    one (s := s23) (i := ⟨23,by decide⟩) ha.1 H23.loaded H23.running H23.pc
      rfl rfl (by
        change e.prog.evalInst (testLast 10) s23 = _
        change (s23.setPState (AddWithCarry64 (get s23 10) 1#64 false).2).advancePC = _
        simp (config := {decide := true}) only [s23, getNext, getPutSame, getPutOther, getPc, getPS, s24] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H23.pc,H23.sp,rfl,rfl⟩)
  have H24 : Ready e a 24 s24 := H23.flags _
  have step24 : Fragment e s24 (e.prog.evalInst (.bCond .EQ (40)) s24) (quiet e 24) :=
    one (s := s24) (i := ⟨24,by decide⟩) ha.1 H24.loaded H24.running H24.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H24.pc,H24.sp,rfl,rfl⟩)
  have br24 : e.prog.evalInst (.bCond .EQ (40)) s24 =
      if parent m a i = missing then s24.setPC (s24.pc+(40)) else s24.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (addr (parent m a i)) 1#64 false).2 then s24.setPC (s24.pc+(40)) else s24.advancePC) = _
    simp only [lastEQ,decide_eq_true_eq,lastEqNum _ (parentBound m a i)]
  rw [br24] at step24
  by_cases lost : parent m a i = missing
  case pos =>
    rw [ite_eq_left lost]
    rw [ite_eq_left (lost)] at step24
    let s34 := s24.setPC (s24.pc+(40))
    have H34 : Ready e a 34 s34 := H24.jump (40) (by decide)
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_left lost]
    have out : Realizes m a (propagate (parent m a) σ i) s34.mem.read8 := by rw [same];exact mem
    obtain ⟨f,walk,post⟩ := nextRow ha n i _ go _ H34 out
      (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
    exact ⟨f,step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (walk)))))),post⟩
  rw [ite_eq_right lost]
  have lp := Nat.lt_trans ((he.order i live).resolve_left lost) live
  rw [ite_eq_right (lost)] at step24
  let s25 := s24.advancePC
  have H25 : Ready e a 25 s25 := H24.follow
  let s26 := (put s25 11 (addr (row a (parent m a i)))).advancePC
  obtain ⟨step25,H26⟩ := logicalStep ha (s := s25) H25 11 (addr (row a (parent m a i)))
    (by decide) (by decide) (nodeAddr 11 10) rfl (by
      change (put s25 11 (get s25 7 + get s25 10 * get s25 8)).advancePC = _
      simp (config := {decide := true}) only [s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, idx, count, base, strideReg, rowAddr] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H25.pc,H25.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step26,H27⟩ := readStep ha (s := s26) H26 11 11 208 (row a (parent m a i)+208)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s26, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by have := bounds he lp;omega : (offset a (parent m a i)+208)+8 ≤ a.extent) hj))
  have val26 : u64At s26.mem.read8 (row a (parent m a i)+208) = σ (parent m a i) := mem.read lp
  rw [val26] at step26 H27
  let s27 := (put s26 11 (addr (σ (parent m a i)))).advancePC
  let s28 := (s27.setPState (AddWithCarry64 (addr (σ (parent m a i))) (~~~(addr 1)) true).2).advancePC
  have step27 : Fragment e s27 s28 (quiet e 27) :=
    one (s := s27) (i := ⟨27,by decide⟩) ha.1 H27.loaded H27.running H27.pc
      rfl rfl (by
        change e.prog.evalInst (cmpN 11 1) s27 = _
        rw [cmpNStep];change (s27.setPState (AddWithCarry64 (get s27 11) (~~~(addr 1)) true).2).advancePC = _
        simp (config := {decide := true}) only [s27, getNext, getPutSame, getPutOther, getPc, getPS, s28] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H27.pc,H27.sp,rfl,rfl⟩)
  have H28 : Ready e a 28 s28 := H27.flags _
  have step28 : Fragment e s28 (e.prog.evalInst (.bCond .NE (24)) s28) (quiet e 28) :=
    one (s := s28) (i := ⟨28,by decide⟩) ha.1 H28.loaded H28.running H28.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H28.pc,H28.sp,rfl,rfl⟩)
  have br28 : e.prog.evalInst (.bCond .NE (24)) s28 =
      if σ (parent m a i) ≠ 1 then s28.setPC (s28.pc+(24)) else s28.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (σ (parent m a i))) (~~~(addr 1)) true).2 then s28.setPC (s28.pc+(24)) else s28.advancePC) = _
    simp only [condNE,decide_eq_true_eq,ne_eq,eqNum _ 1 ((mem.1 _ lp).1) (by decide)]
  rw [br28] at step28
  by_cases bad : σ (parent m a i) = 1
  case neg =>
    rw [ite_eq_right bad]
    rw [ite_eq_left (bad)] at step28
    let s34 := s28.setPC (s28.pc+(24))
    have H34 : Ready e a 34 s34 := H28.jump (24) (by decide)
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_right lost,ite_eq_right bad]
    have out : Realizes m a (propagate (parent m a) σ i) s34.mem.read8 := by rw [same];exact mem
    obtain ⟨f,walk,post⟩ := nextRow ha n i _ go _ H34 out
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
    exact ⟨f,step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (walk)))))))))),post⟩
  rw [ite_eq_left bad]
  rw [ite_eq_right (fun h => h bad)] at step28
  let s29 := s28.advancePC
  have H29 : Ready e a 29 s29 := H28.follow
  obtain ⟨step29,H30⟩ := readStep ha (s := s29) H29 11 9 208 (row a i+208)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s29, s28, s27, s26, s25, s24, s23, s22, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by have := bounds he live;omega : (offset a i+208)+8 ≤ a.extent) hj))
  have val29 : u64At s29.mem.read8 (row a i+208) = σ i := mem.read live
  rw [val29] at step29 H30
  let s30 := (put s29 11 (addr (σ i))).advancePC
  let s31 := (s30.setPState (AddWithCarry64 (addr (σ i)) (~~~(addr 2)) true).2).advancePC
  have step30 : Fragment e s30 s31 (quiet e 30) :=
    one (s := s30) (i := ⟨30,by decide⟩) ha.1 H30.loaded H30.running H30.pc
      rfl rfl (by
        change e.prog.evalInst (cmpN 11 2) s30 = _
        rw [cmpNStep];change (s30.setPState (AddWithCarry64 (get s30 11) (~~~(addr 2)) true).2).advancePC = _
        simp (config := {decide := true}) only [s30, getNext, getPutSame, getPutOther, getPc, getPS, s31] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H30.pc,H30.sp,rfl,rfl⟩)
  have H31 : Ready e a 31 s31 := H30.flags _
  have step31 : Fragment e s31 (e.prog.evalInst (.bCond .NE (12)) s31) (quiet e 31) :=
    one (s := s31) (i := ⟨31,by decide⟩) ha.1 H31.loaded H31.running H31.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩)
  have br31 : e.prog.evalInst (.bCond .NE (12)) s31 =
      if σ i ≠ 2 then s31.setPC (s31.pc+(12)) else s31.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (σ i)) (~~~(addr 2)) true).2 then s31.setPC (s31.pc+(12)) else s31.advancePC) = _
    simp only [condNE,decide_eq_true_eq,ne_eq,eqNum _ 2 ((mem.1 _ live).1) (by decide)]
  rw [br31] at step31
  by_cases pending : σ i = 2
  case neg =>
    rw [ite_eq_right pending]
    rw [ite_eq_left (pending)] at step31
    let s34 := s31.setPC (s31.pc+(12))
    have H34 : Ready e a 34 s34 := H31.jump (12) (by decide)
    have same : propagate (parent m a) σ i = σ := by rw [propagate,ite_eq_right lost,ite_eq_left bad,ite_eq_right pending]
    have out : Realizes m a (propagate (parent m a) σ i) s34.mem.read8 := by rw [same];exact mem
    obtain ⟨f,walk,post⟩ := nextRow ha n i _ go _ H34 out
      (by simp (config := {decide := true}) only [s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, s34, idx, count, base, strideReg] <;> rfl)
    exact ⟨f,step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (walk))))))))))))),post⟩
  rw [ite_eq_left pending]
  rw [ite_eq_right (fun h => h pending)] at step31
  let s32 := s31.advancePC
  have H32 : Ready e a 32 s32 := H31.follow
  let s33 := (put s32 11 (addr 1)).advancePC
  obtain ⟨step32,H33⟩ := logicalStep ha (s := s32) H32 11 (addr 1)
    (by decide) (by decide) (movZ 11 1) rfl (by
      exact movZStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨H32.pc,H32.sp,rfl,rfl⟩) rfl rfl
  have ptr : get s33 9 = addr (row a i) := by simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  obtain ⟨s34,step33,H34,w33,keep34⟩ := storeNext ha (s := s33) H33 (r 11) 9 208 (cell a i) 1
    (by decide) rfl (by rw [ptr,← BitVec.ofNat_add];rfl) (by change get s33 11 = _;simp (config := {decide := true}) only [s33, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (by decide) (cellFit he live) (fun _ h => Or.inr ⟨i,live,h⟩)
  have mem34 := mem.put he live w33
  have out : Realizes m a (propagate (parent m a) σ i) s34.mem.read8 := by
    rw [propagate,ite_eq_right lost,ite_eq_left bad,ite_eq_left pending]
    exact mem34
  obtain ⟨f,walk,post⟩ := nextRow ha n i _ go _ H34 out
      (by simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, keep34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, keep34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, keep34, idx, count, base, strideReg] <;> rfl)
      (by simp (config := {decide := true}) only [s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, getNext, getPutSame, getPutOther, getPc, getPS, keep34, idx, count, base, strideReg] <;> rfl)
  exact ⟨f,step19 _ _ (step20 _ _ (step21 _ _ (step22 _ _ (step23 _ _ (step24 _ _ (step25 _ _ (step26 _ _ (step27 _ _ (step28 _ _ (step29 _ _ (step30 _ _ (step31 _ _ (step32 _ _ (step33 _ _ (walk))))))))))))))),post⟩

private theorem down (he : Entry m a) (ha : admitted e m a) (v : verdict m a = 0)
    (n i : Nat) (σ : Flags) (size : i+n = a.size)
    (correct : ref m a = invalidate (parent m a) n i σ) : Down e m a n i σ := by
  induction n generalizing i σ with
  | succ n ih =>
    exact downStep he ha n i σ (by omega) (ih _ _ (by omega) correct)
  | zero =>
    intro s19 H19 mem idx count base strideReg
    rw [Schedule.down]
    rw [invalidate] at correct
    have ge : ¬ i < a.size := by omega
    let s20 := (s19.setPState (AddWithCarry64 (addr (i)) (~~~(addr a.size)) true).2).advancePC
    have step19 : Fragment e s19 s20 (quiet e 19) :=
      one (s := s19) (i := ⟨19,by decide⟩) ha.1 H19.loaded H19.running H19.pc
        rfl rfl (by
          change e.prog.evalInst (cmpSize) s19 = _
          rw [cmpStep]
          simp (config := {decide := true}) only [getNext, getPutSame, getPutOther, getPc, getPS, idx, count, base, strideReg, s20] <;> rfl)
        (Event.mk.injEq .. |>.mpr ⟨H19.pc,H19.sp,rfl,rfl⟩)
    have H20 : Ready e a 20 s20 := H19.flags _
    have step20 : Fragment e s20 (e.prog.evalInst (.bCond .CS (100)) s20) (quiet e 20) :=
      one (s := s20) (i := ⟨20,by decide⟩) ha.1 H20.loaded H20.running H20.pc
        rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H20.pc,H20.sp,rfl,rfl⟩)
    have br20 : e.prog.evalInst (.bCond .CS (100)) s20 =
        if ¬ i < a.size then s20.setPC (s20.pc+(100)) else s20.advancePC := by
      change (if ConditionHolds .CS (AddWithCarry64 (addr (i)) (~~~(addr a.size)) true).2 then s20.setPC (s20.pc+(100)) else s20.advancePC) = _
      simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by have := sizeBound he;omega),Nat.mod_eq_of_lt (sizeBound he),Nat.not_lt]
    rw [br20] at step20
    rw [ite_eq_left (ge)] at step20
    let s45 := s20.setPC (s20.pc+(100))
    have H45 : Ready e a 45 s45 := H20.jump (100) (by decide)
    obtain ⟨f,walk,post⟩ := finish he ha H45 (correct.symm ▸ mem) v
    exact ⟨f,step19 _ _ (step20 _ _ (walk)),post⟩
theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have H0 : Ready e a 0 s0 :=
    ⟨by simpa [s0,pcAt,ha.1.offset] using ha.2.pc,ha.2.running,ha.2.loaded,(fun _ => rfl),(fun _ h => h),rfl,rfl,
      ha.2.argRegs 0 (by simp [argsList]),ha.2.argRegs 3 (by simp [argsList]),fun _ _ _ => rfl⟩
  have base : get s0 0 = addr a.store := ha.2.argRegs 0 (by simp [argsList])
  have node : get s0 1 = addr a.node := ha.2.argRegs 1 (by simp [argsList])
  have slot : get s0 2 = addr a.slot := ha.2.argRegs 2 (by simp [argsList])
  have fit := he.room
  unfold offset start at fit
  have memory : s0.mem.read8 = m := funext ha.2.memory
  have mem : Realizes m a (flags m a) s0.mem.read8 := by rw [memory];exact initial ..
  rw [footprint,Schedule.path,Schedule.trace]
  obtain ⟨step0,H1⟩ := readStep ha (s := s0) H0 4 1 0 (a.node)
    (by decide) (by decide) rfl ((BitVec.add_zero _).trans node)
    (fun _ hj => Or.inr (Or.inl (addr_within_sub he.nodeFit (by decide : 0+8 ≤ 8) hj)))
  have val0 : u64At s0.mem.read8 (a.node) = index m a := by rw [memory];rfl
  rw [val0] at step0 H1
  let s1 := (put s0 4 (addr (index m a))).advancePC
  obtain ⟨step1,H2⟩ := readStep ha (s := s1) H1 5 2 0 (a.slot)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s1, getNext, getPutSame, getPutOther, getPc, getPS, slot, BitVec.add_zero] <;> rfl)
    (fun _ hj => Or.inr (Or.inr (addr_within_sub he.slotFit (by decide : 0+8 ≤ 8) hj)))
  have val1 : u64At s1.mem.read8 (a.slot) = target m a := by change u64At s0.mem.read8 _ = _;rw [memory];rfl
  rw [val1] at step1 H2
  let s2 := (put s1 5 (addr (target m a))).advancePC
  obtain ⟨step2,H3⟩ := readStep ha (s := s2) H2 6 0 272 (a.store+272)
    (by decide) (by decide) rfl (by rw [H2.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 272+8 ≤ a.extent) hj))
  have val2 : u64At s2.mem.read8 (a.store+272) = a.size := by change u64At s0.mem.read8 _ = _;rw [memory];exact he.count
  rw [val2] at step2 H3
  let s3 := (put s2 6 (addr (a.size))).advancePC
  let s4 := (s3.setPState (AddWithCarry64 (addr (index m a)) (~~~(addr a.size)) true).2).advancePC
  have step3 : Fragment e s3 s4 (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) ha.1 H3.loaded H3.running H3.pc
      rfl rfl (by
        change e.prog.evalInst (cmpSize) s3 = _
        rw [cmpStep]
        simp (config := {decide := true}) only [s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, s4] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  have H4 : Ready e a 4 s4 := H3.flags _
  have step4 : Fragment e s4 (e.prog.evalInst (.bCond .CS (176)) s4) (quiet e 4) :=
    one (s := s4) (i := ⟨4,by decide⟩) ha.1 H4.loaded H4.running H4.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩)
  have br4 : e.prog.evalInst (.bCond .CS (176)) s4 =
      if ¬ index m a < a.size then s4.setPC (s4.pc+(176)) else s4.advancePC := by
    change (if ConditionHolds .CS (AddWithCarry64 (addr (index m a)) (~~~(addr a.size)) true).2 then s4.setPC (s4.pc+(176)) else s4.advancePC) = _
    simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show index m a < 2^64 from SeenSize.u64At_lt m a.node),Nat.mod_eq_of_lt (sizeBound he),Nat.not_lt]
  rw [br4] at step4
  by_cases live : index m a < a.size
  case neg =>
    rw [ite_eq_right live]
    rw [ite_eq_left (live)] at step4
    let s48 := s4.setPC (s4.pc+(176))
    have H48 : Ready e a 48 s48 := H4.jump (176) (by decide)
    have unchanged : ref m a = flags m a := by rw [ref,update,ite_eq_right live]
    obtain ⟨f,walk,post⟩ := unknown he ha H48 (unchanged.symm ▸ mem) (by rw [verdict,ite_eq_right live];rfl)
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (walk))))),post⟩
  rw [ite_eq_left live]
  have v : verdict m a = 0 := by rw [verdict,ite_eq_left live]
  rw [ite_eq_right (fun h => h live)] at step4
  let s5 := s4.advancePC
  have H5 : Ready e a 5 s5 := H4.follow
  obtain ⟨step5,H6⟩ := readStep ha (s := s5) H5 7 0 264 (a.store+264)
    (by decide) (by decide) rfl (by rw [H5.right,← BitVec.ofNat_add])
    (fun _ hj => Or.inl (addr_within_sub he.storeFit (by omega : 264+8 ≤ a.extent) hj))
  have val5 : u64At s5.mem.read8 (a.store+264) = start := by change u64At s0.mem.read8 _ = _;rw [memory];exact he.blocks
  rw [val5] at step5 H6
  let s6 := (put s5 7 (addr (start))).advancePC
  let s7 := (put s6 7 (addr (a.store+start))).advancePC
  obtain ⟨step6,H7⟩ := logicalStep ha (s := s6) H6 7 (addr (a.store+start))
    (by decide) (by decide) (regOp .ADD (r 7) (r 0) (r 7)) rfl (by
      rw [addRegStep,H6.right];simp (config := {decide := true}) only [s6, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩) rfl rfl
  let s8 := (put s7 8 (addr a.shape.bytes)).advancePC
  obtain ⟨step7,H8⟩ := logicalStep ha (s := s7) H7 8 (addr a.shape.bytes)
    (by decide) (by decide) (movZ 8 (BitVec.ofNat 16 a.shape.bytes)) rfl (by
      rw [movZStep]; cases a.shape <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H7.pc,H7.sp,rfl,rfl⟩) rfl rfl
  let s9 := (put s8 9 (addr (row a (index m a)))).advancePC
  obtain ⟨step8,H9⟩ := logicalStep ha (s := s8) H8 9 (addr (row a (index m a)))
    (by decide) (by decide) (nodeAddr 9 4) rfl (by
      change (put s8 9 (get s8 7 + get s8 4 * get s8 8)).advancePC = _
      simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, rowAddr] <;> rfl)
    (Event.mk.injEq .. |>.mpr ⟨H8.pc,H8.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨step9,H10⟩ := readStep ha (s := s9) H9 10 9 208 (row a (index m a)+208)
    (by decide) (by decide) rfl (by simp (config := {decide := true}) only [s9, getNext, getPutSame, getPutOther, getPc, getPS, ← BitVec.ofNat_add] <;> rfl)
    (fun _ hj => by rw [row,Nat.add_assoc];exact Or.inl (addr_within_sub he.storeFit (by have := bounds he live;omega : (offset a (index m a)+208)+8 ≤ a.extent) hj))
  have val9 : u64At s9.mem.read8 (row a (index m a)+208) = flags m a (index m a) := mem.read live
  rw [val9] at step9 H10
  let s10 := (put s9 10 (addr (flags m a (index m a)))).advancePC
  let s11 := (s10.setPState (AddWithCarry64 (addr (flags m a (index m a))) (~~~(addr 2)) true).2).advancePC
  have step10 : Fragment e s10 s11 (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) ha.1 H10.loaded H10.running H10.pc
      rfl rfl (by
        change e.prog.evalInst (cmpN 10 2) s10 = _
        rw [cmpNStep];change (s10.setPState (AddWithCarry64 (get s10 10) (~~~(addr 2)) true).2).advancePC = _
        simp (config := {decide := true}) only [s10, getNext, getPutSame, getPutOther, getPc, getPS, s11] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H10.pc,H10.sp,rfl,rfl⟩)
  have H11 : Ready e a 11 s11 := H10.flags _
  have step11 : Fragment e s11 (e.prog.evalInst (.bCond .NE (136)) s11) (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) ha.1 H11.loaded H11.running H11.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H11.pc,H11.sp,rfl,rfl⟩)
  have br11 : e.prog.evalInst (.bCond .NE (136)) s11 =
      if flags m a (index m a) ≠ 2 then s11.setPC (s11.pc+(136)) else s11.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (flags m a (index m a))) (~~~(addr 2)) true).2 then s11.setPC (s11.pc+(136)) else s11.advancePC) = _
    simp only [condNE,decide_eq_true_eq,ne_eq,eqNum _ 2 ((mem.1 _ live).1) (by decide)]
  rw [br11] at step11
  by_cases pending : flags m a (index m a) = 2
  case neg =>
    rw [ite_eq_right pending]
    rw [ite_eq_left (pending)] at step11
    let s45 := s11.setPC (s11.pc+(136))
    have H45 : Ready e a 45 s45 := H11.jump (136) (by decide)
    have unchanged : ref m a = flags m a := by rw [ref,update,ite_eq_left live,ite_eq_right pending]
    obtain ⟨f,walk,post⟩ := finish he ha H45 (unchanged.symm ▸ mem) v
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (walk)))))))))))),post⟩
  rw [ite_eq_left pending]
  rw [ite_eq_right (fun h => h pending)] at step11
  let s12 := s11.advancePC
  have H12 : Ready e a 12 s12 := H11.follow
  let s13 := (s12.setPState (AddWithCarry64 (addr (target m a)) (~~~(addr 0)) true).2).advancePC
  have step12 : Fragment e s12 s13 (quiet e 12) :=
    one (s := s12) (i := ⟨12,by decide⟩) ha.1 H12.loaded H12.running H12.pc
      rfl rfl (by
        change e.prog.evalInst (cmpN 5 0) s12 = _
        rw [cmpNStep];change (s12.setPState (AddWithCarry64 (get s12 5) (~~~(addr 0)) true).2).advancePC = _
        simp (config := {decide := true}) only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, getNext, getPutSame, getPutOther, getPc, getPS, s13] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H12.pc,H12.sp,rfl,rfl⟩)
  have H13 : Ready e a 13 s13 := H12.flags _
  have step13 : Fragment e s13 (e.prog.evalInst (.bCond .EQ (92)) s13) (quiet e 13) :=
    one (s := s13) (i := ⟨13,by decide⟩) ha.1 H13.loaded H13.running H13.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H13.pc,H13.sp,rfl,rfl⟩)
  have br13 : e.prog.evalInst (.bCond .EQ (92)) s13 =
      if target m a = 0 then s13.setPC (s13.pc+(92)) else s13.advancePC := by
    change (if ConditionHolds .EQ (AddWithCarry64 (addr (target m a)) (~~~(addr 0)) true).2 then s13.setPC (s13.pc+(92)) else s13.advancePC) = _
    simp only [condEQ,decide_eq_true_eq,ne_eq,eqNum _ 0 (show target m a < 2^64 from SeenSize.u64At_lt m a.slot) (by decide)]
  rw [br13] at step13
  by_cases good : target m a = 0
  case pos =>
    rw [ite_eq_left good]
    rw [ite_eq_left (good)] at step13
    let s36 := s13.setPC (s13.pc+(92))
    have H36 : Ready e a 36 s36 := H13.jump (92) (by decide)
    let s37 := (put s36 10 (addr 0)).advancePC
    obtain ⟨step36,H37⟩ := logicalStep ha (s := s36) H36 10 (addr 0)
      (by decide) (by decide) (movZ 10 0) rfl (by
        exact movZStep _ _ _ _)
      (Event.mk.injEq .. |>.mpr ⟨H36.pc,H36.sp,rfl,rfl⟩) rfl rfl
    obtain ⟨f,walk,post⟩ := up he ha v a.size _ (flags m a) live live
      (by rw [ref,update,ite_eq_left live,ite_eq_left pending,ite_eq_left good]) _ H37 mem
      (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, s36, s37] <;> rfl)
      (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, s36, s37] <;> rfl)
      (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, s36, s37] <;> rfl)
      (by simp (config := {decide := true}) only [s13, s12, s11, s10, s9, s8, s7, getNext, getPutSame, getPutOther, getPc, getPS, s36, s37] <;> rfl)
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step36 _ _ walk)))))))))))))),post⟩
  rw [ite_eq_right good]
  rw [ite_eq_right (good)] at step13
  let s14 := s13.advancePC
  have H14 : Ready e a 14 s14 := H13.follow
  let s15 := (s14.setPState (AddWithCarry64 (addr (target m a)) (~~~(addr 1)) true).2).advancePC
  have step14 : Fragment e s14 s15 (quiet e 14) :=
    one (s := s14) (i := ⟨14,by decide⟩) ha.1 H14.loaded H14.running H14.pc
      rfl rfl (by
        change e.prog.evalInst (cmpN 5 1) s14 = _
        rw [cmpNStep];change (s14.setPState (AddWithCarry64 (get s14 5) (~~~(addr 1)) true).2).advancePC = _
        simp (config := {decide := true}) only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, getNext, getPutSame, getPutOther, getPc, getPS, s15] <;> rfl)
      (Event.mk.injEq .. |>.mpr ⟨H14.pc,H14.sp,rfl,rfl⟩)
  have H15 : Ready e a 15 s15 := H14.flags _
  have step15 : Fragment e s15 (e.prog.evalInst (.bCond .NE (120)) s15) (quiet e 15) :=
    one (s := s15) (i := ⟨15,by decide⟩) ha.1 H15.loaded H15.running H15.pc
      rfl rfl rfl (Event.mk.injEq .. |>.mpr ⟨H15.pc,H15.sp,rfl,rfl⟩)
  have br15 : e.prog.evalInst (.bCond .NE (120)) s15 =
      if target m a ≠ 1 then s15.setPC (s15.pc+(120)) else s15.advancePC := by
    change (if ConditionHolds .NE (AddWithCarry64 (addr (target m a)) (~~~(addr 1)) true).2 then s15.setPC (s15.pc+(120)) else s15.advancePC) = _
    simp only [condNE,decide_eq_true_eq,ne_eq,eqNum _ 1 (show target m a < 2^64 from SeenSize.u64At_lt m a.slot) (by decide)]
  rw [br15] at step15
  by_cases bad : target m a = 1
  case neg =>
    rw [ite_eq_right bad]
    rw [ite_eq_left (bad)] at step15
    let s45 := s15.setPC (s15.pc+(120))
    have H45 : Ready e a 45 s45 := H15.jump (120) (by decide)
    have unchanged : ref m a = flags m a := by rw [ref,update,ite_eq_left live,ite_eq_left pending,ite_eq_right good,ite_eq_right bad]
    obtain ⟨f,walk,post⟩ := finish he ha H45 (unchanged.symm ▸ mem) v
    exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (walk)))))))))))))))),post⟩
  rw [ite_eq_left bad]
  rw [ite_eq_right (fun h => h bad)] at step15
  let s16 := s15.advancePC
  have H16 : Ready e a 16 s16 := H15.follow
  let s17 := (put s16 10 (addr 1)).advancePC
  obtain ⟨step16,H17⟩ := logicalStep ha (s := s16) H16 10 (addr 1)
    (by decide) (by decide) (movZ 10 1) rfl (by
      exact movZStep _ _ _ _)
    (Event.mk.injEq .. |>.mpr ⟨H16.pc,H16.sp,rfl,rfl⟩) rfl rfl
  have ptr : get s17 9 = addr (row a (index m a)) := by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl
  obtain ⟨s18,step17,H18,w17,keep18⟩ := storeNext ha (s := s17) H17 (r 10) 9 208 (cell a (index m a)) 1
    (by decide) rfl (by rw [ptr,← BitVec.ofNat_add];rfl) (by change get s17 10 = _;simp (config := {decide := true}) only [s17, getNext, getPutSame, getPutOther, getPc, getPS] <;> rfl)
    (by decide) (cellFit he live) (fun _ h => Or.inr ⟨index m a,live,h⟩)
  have mem18 := mem.put he live w17
  have idx : get s18 4 = addr (index m a) := by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, getNext, getPutSame, getPutOther, getPc, getPS, keep18] <;> rfl
  let s19 := (put s18 4 (addr (index m a+1))).advancePC
  obtain ⟨step18,H19⟩ := logicalStep ha (s := s18) H18 4 (addr (index m a+1))
    (by decide) (by decide) (immOp .ADD 4 4 1) rfl (by
      rw [lantern_app_store_slot.addOneStep,idx,show addr (index m a+1) = addr (index m a) + addr 1 from BitVec.ofNat_add ..];rfl)
    (Event.mk.injEq .. |>.mpr ⟨H18.pc,H18.sp,rfl,rfl⟩) rfl rfl
  obtain ⟨f,walk,post⟩ := down he ha v (a.size-(index m a+1)) (index m a+1) (set (flags m a) (index m a) 1)
    (by omega) (by rw [ref,update,ite_eq_left live,ite_eq_left pending,ite_eq_right good,ite_eq_left bad]) _ H19 mem18
    (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, getNext, getPutSame, getPutOther, getPc, getPS, s19, keep18] <;> rfl)
    (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, getNext, getPutSame, getPutOther, getPc, getPS, s19, keep18] <;> rfl)
    (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, getNext, getPutSame, getPutOther, getPc, getPS, s19, keep18] <;> rfl)
    (by simp (config := {decide := true}) only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, getNext, getPutSame, getPutOther, getPc, getPS, s19, keep18] <;> rfl)
  exact ⟨f,step0 _ _ (step1 _ _ (step2 _ _ (step3 _ _ (step4 _ _ (step5 _ _ (step6 _ _ (step7 _ _ (step8 _ _ (step9 _ _ (step10 _ _ (step11 _ _ (step12 _ _ (step13 _ _ (step14 _ _ (step15 _ _ (step16 _ _ (step17 _ _ (step18 _ _ (walk))))))))))))))))))),post⟩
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
    fun h _ _ => (h out.1).elim, fun _ => rfl, ?_, ?_, hs.steps, rfl⟩, retOk.1⟩
  · intro c hc
    change c ∈ calls e trace at hc
    rw [hs.silent] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackUse_eq_zero_of_sp e _ hs.sp)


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

abbrev ControlTrace := Lantern.Reference.StorePayloadStatus.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp hm ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  exact congrArg (List.map Event.pc) (sameLog he₁ hp hm)

private def sampleArgs : Args := ⟨.minimal, .gloas, 0x2000038, 0x2010000, 0x2020000, 0x2100000, 2552, 1⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words .minimalG).toList
private def sampleData (p : Lantern.Reference.Address) : BitVec 8 :=
  if p.toNat = 0x2000038 then 248 else
  if p.toNat = 0x2000039 then 9 else
  if p.toNat = 0x2000140 then 176 else
  if p.toNat = 0x2000141 then 8 else
  if p.toNat = 0x2000148 then 1 else
  if p.toNat = 0x2000150 then 248 else
  if p.toNat = 0x2000151 then 9 else
  if 0x20009f0 ≤ p.toNat ∧ p.toNat < 0x20009f8 then 255 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 208 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := (((RegFile.empty.write 0 (addr sampleArgs.store)).write 1 (addr sampleArgs.node)).write 2 (addr sampleArgs.slot)).write 3 (addr sampleArgs.out)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 208
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 208 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 208),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 208 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 208 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 208))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  refine ⟨(sampleEnv), (sampleMem).read8, sampleArgs, ?_, ?_⟩
  · change Entry (sampleMem).read8 sampleArgs
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi; change i < 1 at hi; have h : i = 0 := (by omega); subst i; decide +kernel)
      | (decide +kernel)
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
      have lim : 0x2000000 ≤ q.toNat := by
        change Writable sampleArgs q at hq
        rcases hq with hq | ⟨i,lt,hq⟩
        · change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
          omega
        · change i < 1 at lt
          have eq : i = 0 := by omega
          subst i
          change 0x20009b8 ≤ q.toNat ∧ q.toNat < 0x20009b8 + 8 at hq
          omega
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 208 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 2552) ∨
        (0x2010000 ≤ q.toNat ∧ q.toNat < 0x2010000 + 8) ∨
        (0x2020000 ≤ q.toNat ∧ q.toNat < 0x2020000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      have lim : 0x2000000 ≤ q.toNat := by
        change Writable sampleArgs q at hq
        rcases hq with hq | ⟨i,lt,hq⟩
        · change 0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8 at hq
          omega
        · change i < 1 at lt
          have eq : i = 0 := by omega
          subst i
          change 0x20009b8 ≤ q.toNat ∧ q.toNat < 0x20009b8 + 8 at hq
          omega
      exact (samplePerm) q (by omega)


end Lantern.Proofs.ARM64.lantern_store_payload_status

namespace Lantern.ARM64.lantern_store_payload_status

abbrev machine := Lantern.Proofs.ARM64.lantern_store_payload_status.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_store_payload_status.stepBound

theorem equal : Lantern.Reference.StorePayloadStatus.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_store_payload_status.equal

theorem publicTrace : Lantern.Reference.StorePayloadStatus.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_store_payload_status.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.StorePayloadStatus.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_store_payload_status.nonVacuity

theorem controlTrace : Lantern.Proofs.ARM64.lantern_store_payload_status.ControlTrace :=
  Lantern.Proofs.ARM64.lantern_store_payload_status.controlTrace

end Lantern.ARM64.lantern_store_payload_status
