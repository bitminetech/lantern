import LanternReference.NodeAttnetsSet
import LanternModels.ARM64.lantern_node_attnets_setImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.lantern_node_attnets_set

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeAttnetsSet
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000


abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

abbrev words := lantern_node_attnets_set.words0

private def readField (dst base : Nat) (off : BitVec 64) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r base) off)

private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

def instrs : Array Instr :=
  #[readField 9 0 0, readField 10 1 0, regOp .SUBS .xzr (r 9) (r 10), .bCond .EQ 24,
    readField 11 2 0, immOp .ADD 11 11 1, .cbz .W64 false (r 11) 20,
    publish 9 1 0, publish 11 2 0, movZ 0 0, retInst, movZ 0 4, retInst]

theorem decoded (i : Fin 13) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 52
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 ((spec).readable m a) ((spec).writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 13} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, by exact i.isLt⟩]
  have ix : i.val < (words).size := by exact i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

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

private theorem codeAfterStore {e : Env} (h : Image e) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 52 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 52 := hsize ▸ hi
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

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 13}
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

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (n i : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e i
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j
  loaded : e.prog.CodeLoaded s.mem
  args : ∀ j, j < 3 → get s j = get e.state j
  read : ∀ p, Readable a p → s.mem.canRead p 1 = true
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ (machine).returned e f ∧
    Post m a (get f 0).toNat f.mem.read8

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {n i : Nat}

private theorem Ready.advance (h : Ready e m a n i s) (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 11)
    (v : BitVec 64) : Ready e m a n (i+1) (put s j v).advancePC := by
  refine ⟨advancePcAt (s := put s j v) h.pc,h.running,h.sp,h.fp,?_,h.loaded,?_,h.read,h.write⟩
  · intro r l u
    rw [getNext,getPutOther _ _ _ _ (apartReg l u (by omega : j < 18)),h.saved r l u]
  intro r hr
  have ne : BitVec.ofNat 5 r ≠ BitVec.ofNat 5 j := by
    intro heq
    have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at this
    omega
  rw [getNext,getPutOther _ _ _ _ ne,h.args r hr]

private theorem register (ha : admitted e m a) (h : Ready e m a n i s) (bound : i < 13)
    (j : Nat) (lo : 9 ≤ j) (hi : j ≤ 11) (v : BitVec 64)
    (nr : isReturn (instrs)[i]! = false) (nc : isCall (instrs)[i]! = false)
    (cpu : e.prog.evalInst (instrs)[i]! s = (put s j v).advancePC)
    (acc : List DataAccess)
    (obs : event (instrs)[i]! s = ⟨pcAt e i,e.state.sp,acc,none⟩)
    (log : List Event) (next : ∀ t, Ready e m a n (i+1) t → t.mem = s.mem → get t j = v →
      (∀ b, b < 31 → b ≠ j → get t b = get s b) → Runs e m a t log) :
    Runs e m a s (⟨pcAt e i,e.state.sp,acc,none⟩::log) := by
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



private theorem store (ha : admitted e m a) (h : Ready e m a n i s)
    (src base out : Nat) (v : BitVec 64) (hf : Fits out 8)
    (allow : ∀ p, Within out 8 p → Writable a p)
    (hi : i < 13) (fetchOp : (instrs)[i]! = publish src base 0)
    (ptr : get s base = addr out) (val : get s src = v) (log : List Event)
    (next : ∀ t, Ready e m a n (i+1) t → (∀ j, get t j = get s j) →
      HoldsU64 t.mem.read8 out v.toNat → (∀ p, ¬Within out 8 p → t.mem.read8 p = s.mem.read8 p) →
      Runs e m a t log) :
    Runs e m a s (wr e i out::log) := by
  let post := s.mem.write64 (addr out) v
  let t := (s.setMem post).advancePC
  have dest : get s base + 0 = addr out := by
    rw [ptr];exact BitVec.add_zero _
  have perm : s.mem.canWrite (get s base + 0) 8 = true := by
    rw [dest]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (allow _
      (addr_within_sub hf (by decide : 0+8 ≤ 8) hj)))
  have step : Fragment e s t (wr e i out) := by
    apply one (i := ⟨i,hi⟩) ha.1 h.loaded h.running h.pc
    all_goals rw [fetchOp]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ perm,dest,val]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) dest,rfl⟩
  have ht : Ready e m a n (i+1) t := by
    refine ⟨advancePcAt (s := s.setMem post) h.pc,h.running,h.sp,h.fp,h.saved,?_,h.args,?_,?_⟩
    · exact codeAfterStore ha.1 hf v (fun q hq => ha.2.dataApart q (allow _ hq)) h.loaded
    · intro p hp
      have hr := h.read p hp
      change post.canRead p 1 = true
      simp only [post,Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true,perm_write64] at hr ⊢
      refine ⟨hr.1,?_⟩
      have hl : s.mem.isLazyFree p = false := by simpa using hr.2
      simp [isLazyFree_write64_false s.mem (addr out) p v hl]
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp
  obtain ⟨f,walk,rest⟩ := next t ht (fun _ => rfl)
    ⟨v.isLt,readLE_write64 s.mem _ v hf⟩ (read8_write64_outside s.mem _ hf v)
  exact ⟨f,step _ _ walk,rest⟩

private theorem Ready.arg (h : Ready e m a n i s) (ha : admitted e m a) (j : Nat)
    (hj : j < 3) : get s j = addr ((argsList a)[j]'hj) :=
  (h.args j hj).trans (ha.2.argRegs j hj)

private theorem Ready.readWord (h : Ready e m a n i s) {p : Nat}
    (fit : Fits p 8) (allow : ∀ q, Within p 8 q → Readable a q) :
    s.mem.canRead (addr p) 8 = true ∧ s.mem.read64 (addr p) = addr (u64At s.mem.read8 p) := by
  refine ⟨canRead8_of_canRead1 _ _ (fun _ hj => h.read _ (allow _ (addr_within_sub fit
    (by decide : 0+8 ≤ 8) hj))),?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)]

private theorem done (ha : admitted e m a) (i : Nat) (status : BitVec 16) (hi : i+1 < 13)
    (hz : (instrs)[i]! = movZ 0 status) (hr : (instrs)[i+1]! = retInst)
    (s : State) (ps : s.pc = pcAt e i) (run : s.status = .Running)
    (sp : s.sp = e.state.sp) (fp : floatingState s = floatingState e.state)
    (saved : ∀ j, 18 ≤ j → j ≤ 30 → get s j = get e.state j)
    (hc : e.prog.CodeLoaded s.mem)
    (post : Post m a (status.zeroExtend 64).toNat s.mem.read8) :
    Runs e m a s [quiet e i,quiet e (i+1)] := by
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


private theorem zeroBranch (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 11) 20) s =
      s.setPC (if get s 11 = 0 then s.pc + 20 else s.pc + 4) := by
  by_cases hz : s.readReg64 (r 11) = 0#64 <;>
    simp [Program.evalInst,execInstWithSvc,State.readReg,Lantern.Proofs.ARM64.lantern_app_store_slot.get,hz,State.advancePC,State.setPC]

private theorem Ready.jump (h : Ready e m a n i s) (j : Nat) (d : BitVec 64)
    (off : addr (4*i) + d = addr (4*j)) : Ready e m a n j (s.setPC (s.pc+d)) :=
  ⟨by change s.pc+d = pcAt e j; rw [h.pc,pcAt,pcAt,BitVec.add_assoc,off],
   h.running,h.sp,h.fp,h.saved,h.loaded,h.args,h.read,h.write⟩

def footprint (e : Env) (a : Args) (path : Path) : List Event :=
  rd e 0 a.requested 8 :: rd e 1 a.current 8 :: quiet e 2 :: quiet e 3 ::
  match path with
  | .same => [quiet e 9,quiet e 10]
  | .full => [rd e 4 a.seq 8,quiet e 5,quiet e 6,quiet e 11,quiet e 12]
  | .update => [rd e 4 a.seq 8,quiet e 5,quiet e 6,wr e 7 a.current,wr e 8 a.seq,quiet e 9,quiet e 10]


theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.state (footprint e a (route m a)) := by
  let s0 := e.state
  have h := ha.2
  have H0 : Ready e m a 0 0 s0 :=
    ⟨by simpa only [s0,pcAt,ha.1.offset] using h.pc,h.running,rfl,rfl,fun _ _ _ => rfl,
      h.loaded,fun _ _ => rfl,h.readPerm,fun q hq => (h.writePerm q hq).2⟩



  have M0 : s0.mem.read8 = m := funext h.memory
  have ptr0 : get s0 0 + addr 0 = addr a.requested := by
    rw [show get s0 0 = addr a.requested from H0.arg ha 0 (by decide),BitVec.add_zero]
  have read0 := H0.readWord he.requestFit (fun _ hp => .inl hp)
  refine register ha H0 (by decide) 9 (by decide) (by decide) (addr (u64At m a.requested)) rfl rfl ?_
    [⟨false,addr a.requested,8⟩] (Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr0,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 9 0 (addr 0)) s0 = _
    rw [loadField _ _ _ _ _ (by rw [ptr0];exact read0.1),ptr0,read0.2,M0]
  intro s1 H1 mem1 val1 keep1
  have M1 : s1.mem.read8 = m := by rw [mem1,M0]
  have ptr1 : get s1 1 + addr 0 = addr a.current := by
    rw [show get s1 1 = addr a.current from H1.arg ha 1 (by decide),BitVec.add_zero]
  have read1 := H1.readWord he.currentFit (fun _ hp => .inr (.inl hp))
  refine register ha H1 (by decide) 10 (by decide) (by decide) (addr (u64At m a.current)) rfl rfl ?_
    [⟨false,addr a.current,8⟩] (Event.mk.injEq .. |>.mpr ⟨H1.pc,H1.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr1,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 10 1 (addr 0)) s1 = _
    rw [loadField _ _ _ _ _ (by rw [ptr1];exact read1.1),ptr1,read1.2,M1]
  intro s2 H2 mem2 val2 keep2
  have M2 : s2.mem.read8 = m := by rw [mem2,M1]
  let flags := (AddWithCarry64 (get s2 9) (~~~get s2 10) true).2
  let s3 := (s2.setPState flags).advancePC
  have H3 : Ready e m a 0 3 s3 :=
    ⟨advancePcAt (s := s2.setPState flags) H2.pc,H2.running,H2.sp,H2.fp,H2.saved,H2.loaded,H2.args,H2.read,H2.write⟩
  have cmp : Fragment e s2 s3 (quiet e 2) := one (i := ⟨2,by decide⟩) ha.1 H2.loaded H2.running H2.pc
    rfl rfl (cmpStep _ _ 9 10) (Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩)
  have want : get s2 9 = wanted m a := (keep2 9 (by decide) (by decide)).trans val1
  have cond : ConditionHolds .EQ s3.pstate = decide (wanted m a = old m a) := by
    change (AddWithCarry64 (get s2 9) (~~~get s2 10) true).2.z = _
    rw [subZ,want,val2]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,subZero,old] <;> exact ⟨fun h => decide_eq_true h, of_decide_eq_true⟩
  have br := one (i := ⟨3,by decide⟩) (s := s3) (ev := quiet e 3) ha.1 H3.loaded H3.running H3.pc
    rfl rfl (condBranch _ _ _ 24 _ cond) (Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩)
  refine thenRun cmp (thenRun br ?_)
  by_cases eq : wanted m a = old m a
  · have path : route m a = .same := ite_eq_left eq
    rw [decide_eq_true eq,ite_eq_left rfl,path]
    have J := H3.jump 9 24 rfl
    refine done ha 9 0 (by decide) rfl rfl _ J.pc J.running J.sp J.fp J.saved J.loaded ?_
    change Post m a (codeOf .same) s2.mem.read8
    rw [M2]; exact noWrite path (by decide)
  rw [decide_eq_false eq,ite_eq_right Bool.false_ne_true]
  let s4 := s3.setPC (s3.pc+4)
  have H4 := H3.jump 4 4 rfl
  have M4 : s4.mem.read8 = m := M2
  have tail : ∃ l, (footprint e a (route m a)).drop 4 = rd e 4 a.seq 8 :: quiet e 5 :: quiet e 6 :: l ∧
      l = (if bumped m a = 0 then [quiet e 11,quiet e 12] else
        [wr e 7 a.current,wr e 8 a.seq,quiet e 9,quiet e 10]) := by
    simp only [route,eq,ite_false];split <;> exact ⟨_,rfl,rfl⟩
  obtain ⟨l,hlog,rfl⟩ := tail
  change Runs e m a s4 ((footprint e a (route m a)).drop 4)
  rw [hlog]
  have ptr4 : get s4 2 + addr 0 = addr a.seq := by
    rw [show get s4 2 = addr a.seq from H4.arg ha 2 (by decide),BitVec.add_zero]
  have read4 := H4.readWord he.seqFit (fun _ hp => .inr (.inr hp))
  refine register ha H4 (by decide) 11 (by decide) (by decide) (addr (u64At m a.seq)) rfl rfl ?_
    [⟨false,addr a.seq,8⟩] (Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,congrArg (fun p => [DataAccess.mk false p 8]) ptr4,rfl⟩) _ ?_
  · change e.prog.evalInst (readField 11 2 (addr 0)) s4 = _
    rw [loadField _ _ _ _ _ (by rw [ptr4];exact read4.1),ptr4,read4.2,M4]
  intro s5 H5 mem5 val5 keep5
  have M5 : s5.mem.read8 = m := by rw [mem5,M4]
  refine register ha H5 (by decide) 11 (by decide) (by decide) (bumped m a) rfl rfl ?_
    [] (Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩) _ ?_
  · change e.prog.evalInst (immOp .ADD 11 11 1) s5 = _
    rw [incStep,val5];rfl
  intro s6 H6 mem6 val6 keep6
  have M6 : s6.mem.read8 = m := by rw [mem6,M5]
  have test := one (i := ⟨6,by decide⟩) (s := s6) (ev := quiet e 6) ha.1 H6.loaded H6.running H6.pc
    rfl rfl (zeroBranch _ _) (Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩)
  refine thenRun test ?_
  rw [val6]
  by_cases z : bumped m a = 0
  · have path : route m a = .full := by rw [route,ite_eq_right eq,ite_eq_left z]
    rw [ite_eq_left z,ite_eq_left z]
    have J := H6.jump 11 20 rfl
    refine done ha 11 4 (by decide) rfl rfl _ J.pc J.running J.sp J.fp J.saved J.loaded ?_
    change Post m a (codeOf .full) s6.mem.read8
    rw [M6];exact noWrite path (by decide)
  rw [ite_eq_right z,ite_eq_right z]
  have path : route m a = .update := by rw [route,ite_eq_right eq,ite_eq_right z]
  have J := H6.jump 7 4 rfl
  have val : get s6 9 = wanted m a :=
    (keep6 9 (by decide) (by decide)).trans ((keep5 9 (by decide) (by decide)).trans want)
  refine store ha J 9 1 a.current (wanted m a) he.currentFit (fun _ h => .inl h)
    (by decide) rfl (J.arg ha 1 (by decide)) val _ ?_
  intro s8 H8 keep8 w first
  refine store ha H8 11 2 a.seq (bumped m a) he.seqFit (fun _ h => .inr h)
    (by decide) rfl (H8.arg ha 2 (by decide)) ((keep8 _).trans val6) _ ?_
  intro s9 H9 _ n last
  refine done ha 9 0 (by decide) rfl rfl _ H9.pc H9.running H9.sp H9.fp H9.saved H9.loaded ?_
  exact changed he path w (fun p h => (first p h).trans (congrFun M6 p)) n last

private theorem inside {p n off : Nat} {w : Bool} {q : Lantern.Reference.Address}
    (fit : Fits p n) (limit : off+8 ≤ n)
    (hp : q ∈ (DataAccess.mk w (addr (p+off)) 8).addresses) : Within p n q := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact addr_within_sub fit limit (List.mem_range.mp hj)



private theorem access (e : Env) (he : Entry m a) (path : Path)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e a path)) :
    if w then (spec).writable m a q else (spec).readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  have all : x ∈ [DataAccess.mk false (addr a.requested) 8, ⟨false,addr a.current,8⟩, ⟨false,addr a.seq,8⟩,
      ⟨true,addr a.current,8⟩, ⟨true,addr a.seq,8⟩] := by
    cases path
    · change x ∈ [DataAccess.mk false (addr a.requested) 8, ⟨false,addr a.current,8⟩] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp
    · change x ∈ [DataAccess.mk false (addr a.requested) 8, ⟨false,addr a.current,8⟩, ⟨false,addr a.seq,8⟩] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp
    · exact hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at all
  rcases all with rfl | rfl | rfl | rfl | rfl
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 0) (w := false) he.requestFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (Or.inl (inside (off := 0) (w := false) he.currentFit (by decide) hq))
  · rw [← beq_iff_eq.mp hw];exact Or.inr (Or.inr (inside (off := 0) (w := false) he.seqFit (by decide) hq))
  · rw [← beq_iff_eq.mp hw];exact Or.inl (inside (off := 0) (w := true) he.currentFit (by decide) hq)
  · rw [← beq_iff_eq.mp hw];exact Or.inr (inside (off := 0) (w := true) he.seqFit (by decide) hq)

theorem equal : (spec).Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, post⟩ := execution ha he
  generalize route m a = path at walk
  refine ⟨⟨t, project e t (footprint e a path), footprint e a path, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨post.ok, fun q hq => Or.inl (access e he path true q hq),
    fun q hq => Or.inl (access e he path false q hq), fun q hq _ _ => post.frame q hq,

    post.rollback, fun _ => rfl, ?_, ?_, ?_, rfl⟩, retOk⟩
  · intro c hc
    change c ∈ calls e (footprint e a path) at hc
    cases path <;> exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a path) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    intro ev hev
    cases path <;> simp only [footprint,List.mem_cons,List.not_mem_nil,or_false] at hev
    · rcases hev with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · change (footprint e a path).length ≤ 11
    cases path <;> exact Nat.le_of_ble_eq_true rfl

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp pub ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2, sameRoute he₁ (fun p h => pub p h (fun h => h))]
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (path : Path) (w : Bool) : dataBytes e₁ w (footprint e₁ a path) = dataBytes e₂ w (footprint e₂ a path) := by
    cases path <;> simp only [dataBytes, footprint, quiet, rd, wr, pcAt, stack, image, hb, hz, hk, hs]
  generalize route m₂ a = path
  refine ⟨hd path false,hd path true,?_,?_,?_⟩ <;> cases path <;> rfl

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.NodeAttnetsSet.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp pub ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution ha₁ he₁
  obtain ⟨_, hw₂, _⟩ := execution ha₂ he₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2, sameRoute he₁ (fun p h => pub p h (fun h => h))]
  cases route m₂ a
  all_goals simp only [footprint, quiet, rd, wr, pcAt, hp.1, hp.2.2.2.2.2.1]



private def sampleArgs : Args := ⟨0x2000038, 0x2100000, 0x2200000⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (q : Lantern.Reference.Address) : BitVec 8 :=
  if q = 0x2000038 then 88 else 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 52 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := ((RegFile.empty.write 0 (addr sampleArgs.requested)).write 1 (addr sampleArgs.current)).write 2 (addr sampleArgs.seq)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 52
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 52 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 52),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 52 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 52 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 52))]
  simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc]
  exact ⟨rfl, rfl⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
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
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) ∨ (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8) at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 52 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      change (0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 8) ∨ (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) ∨ (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8) at hq
      exact ((samplePerm) q (by omega)).1
    · intro q hq
      change (0x2100000 ≤ q.toNat ∧ q.toNat < 0x2100000 + 8) ∨ (0x2200000 ≤ q.toNat ∧ q.toNat < 0x2200000 + 8) at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.lantern_node_attnets_set
