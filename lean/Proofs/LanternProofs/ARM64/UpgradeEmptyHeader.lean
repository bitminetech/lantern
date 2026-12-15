import LanternReference.UpgradeEmptyHeader
import LanternModels.ARM64.lantern_upgrade_empty_headerImage
import LanternProofs.ARM64.lantern_seen_size.Execution
import LanternProofs.ARM64.lantern_app_store_slot.Loop

namespace Lantern.ARM64.UpgradeEmptyHeader

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.UpgradeEmptyHeader
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 74


abbrev words := lantern_upgrade_empty_header.words0


private def publish (src base : Nat) (off : BitVec 64) : Instr :=
  .str .X64 (r src) (.Offset (r base) off)

private def src (n : Nat) := if n = 0 ∨ n = 56 then 9 else 10

def instrs : Array Instr :=
  #[movZ 9 560, movZ 10 0,
    publish 9 0 0, publish 10 0 8, publish 10 0 16, publish 10 0 24, publish 10 0 32,
    publish 10 0 40, publish 10 0 48, publish 10 0 56, publish 10 0 64, publish 10 0 72,
    publish 10 0 80, publish 10 0 88, publish 10 0 96, publish 10 0 104, publish 10 0 112,
    publish 10 0 120, publish 10 0 128, publish 10 0 136, publish 10 0 144, publish 10 0 152,
    publish 10 0 160, publish 10 0 168, publish 10 0 176, publish 10 0 184, publish 10 0 192,
    publish 10 0 200, publish 10 0 208, publish 10 0 216, publish 10 0 224, publish 10 0 232,
    publish 10 0 240, publish 10 0 248, publish 10 0 256, publish 10 0 264, publish 10 0 272,
    publish 10 0 280, publish 10 0 288, publish 10 0 296, publish 10 0 304, publish 10 0 312,
    publish 10 0 320, publish 10 0 328, publish 10 0 336, publish 10 0 344, publish 10 0 352,
    publish 10 0 360, publish 10 0 368, publish 10 0 376, publish 10 0 384, publish 10 0 392,
    publish 10 0 400, publish 10 0 408, publish 10 0 416, publish 10 0 424, publish 10 0 432,
    publish 10 0 440, publish 9 0 448, publish 10 0 456, publish 10 0 464, publish 10 0 472,
    publish 10 0 480, publish 10 0 488, publish 10 0 496, publish 10 0 504, publish 10 0 512,
    publish 10 0 520, publish 10 0 528, publish 10 0 536, publish 10 0 544, publish 10 0 552,
    movZ 0 0, retInst]

private theorem fetchWrite (n : Fin 70) :
    instrs[2+n.val]! = publish (src n.val) 0 (addr (n.val*8)) := by decide +revert

theorem decoded (i : Fin 74) : decode (words)[i.val]! = some (instrs)[i.val]! := by decide +revert

def program (e : Env) : Program := .ofWords e.base (words).toList

structure Image (e : Env) : Prop where
  offset : e.entryOffset = 0
  size : e.textBytes = 296
  prog : e.prog = program e
  mkEvent : e.mkEvent = event

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image e ∧ Admissible (argsList a) 0 (spec.readable m a) (spec.writable m a) e m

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
    (placed : e.prog.CodeLoaded s.mem) {i : Fin 74} (pc : s.pc = pcAt e i.val) :
    e.prog.fetchMem s.mem s.pc = some (instrs)[i.val]! := by
  rw [h.prog] at placed ⊢
  rw [pc, pcAt, program, fetch_word_at _ _ _ placed ⟨i.val, i.isLt⟩]
  have ix : i.val < (words).size := i.isLt
  simpa only [getElem!_pos (words) i.val ix] using decoded i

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
  have hsize : e.prog.code.length = 296 := by
    rw [h.prog, program, ofWords_code_length]
    decide
  have hbase : e.prog.base = e.base := by rw [h.prog, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 296 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

local instance : Inhabited Event := ⟨⟨0, 0, [], none⟩⟩

private abbrev Fragment (e : Env) (s t : State) (ev : Event) : Prop :=
  ∀ f events, DWalk e.prog e.mkEvent 0 t f events → DWalk e.prog e.mkEvent 0 s f (ev :: events)

private theorem one {e : Env} {s t : State} {ev : Event} {i : Fin 74}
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

private def quiet (e : Env) (i : Nat) : Event := ⟨pcAt e i,e.state.sp,[],none⟩

private structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) (s : State) : Prop where
  pc : s.pc = pcAt e (2+n)
  running : s.status = .Running
  sp : s.sp = e.state.sp
  fp : floatingState s = floatingState e.state
  saved : ∀ k, 18 ≤ k → k ≤ 30 → get s k = get e.state k
  loaded : e.prog.CodeLoaded s.mem
  dest : get s 0 = addr (dst a)
  size : get s 9 = addr 560
  zero : get s 10 = addr 0
  write : ∀ p, Writable a p → s.mem.canWrite p 1 = true
  copied : Copied m a n s.mem.read8

private def Runs (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (log : List Event) :=
  ∃ f, DWalk e.prog e.mkEvent 0 s f log ∧ machine.returned e f ∧
    spec.result m a (get f 0).toNat f.mem.read8 ∧
    (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p)

private def writes (e : Env) (a : Args) : Nat → Nat → List Event
  | _, 0 => [quiet e 72,quiet e 73]
  | j, k+1 => ⟨pcAt e (2+j),e.state.sp,[⟨true,addr (dst a+j*8),8⟩],none⟩ :: writes e a (j+1) k

def footprint (e : Env) (a : Args) := quiet e 0 :: quiet e 1 :: writes e a 0 70

private theorem wordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (he : Entry m a) (ha : admitted e m a) (n : Nat) (hn : n < 70)
    {s : State} (h : Ready e m a n s) (log : List Event)
    (next : ∀ u, Ready e m a (n+1) u → Runs e m a u log) :
    Runs e m a s (⟨pcAt e (2+n),e.state.sp,[⟨true,addr (dst a+n*8),8⟩],none⟩ :: log) := by
  let val := addr (field n)
  let post := s.mem.write64 (addr (dst a+n*8)) val
  let u := (s.setMem post).advancePC
  have source : get s (src n) = val := by
    unfold src val field
    split
    · exact h.size
    · exact h.zero
  have dest : get s 0 + addr (n*8) = addr (dst a+n*8) := by
    rw [h.dest,← BitVec.ofNat_add]
  have limit : n*8+8 ≤ 560 := by omega
  have hw : s.mem.canWrite (get s 0 + addr (n*8)) 8 = true := by
    rw [dest]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.write _ (addr_within_sub he.outFits limit hj))
  have w : Fragment e s u ⟨pcAt e (2+n),e.state.sp,[⟨true,addr (dst a+n*8),8⟩],none⟩ := by
    have inst := fetchWrite ⟨n,hn⟩
    change instrs[2+n]! = _ at inst
    apply one (s := s) (i := ⟨2+n,by omega⟩) ha.1 h.loaded h.running h.pc
    all_goals rw [inst]
    · rfl
    · rfl
    · rw [storeStep _ _ _ _ _ hw,dest,source]
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk true p 8]) dest,rfl⟩
  have hf := he.wordFits limit
  have last : Ready e m a (n+1) u := by
    refine ⟨?_,h.running,h.sp,h.fp,h.saved,?_,h.dest,h.size,h.zero,?_,?_⟩
    · rw [show 2+(n+1) = 2+n+1 by omega]
      exact advancePcAt (s := s.setMem post) h.pc
    · exact codeAfterStore ha.1 hf val (fun p hp => ha.2.dataApart p (offsetWrite limit hp)) h.loaded
    · intro p hp
      change post.canWrite p 1 = true
      simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.write p hp
    · apply h.copied.next he hn
      · exact ⟨field_lt n,(readLE_write64 s.mem _ val hf).trans (Nat.mod_eq_of_lt (field_lt n))⟩
      · exact read8_write64_outside s.mem _ hf val
  obtain ⟨f,walk,postcondition⟩ := next _ last
  exact ⟨f,w _ _ walk,postcondition⟩

private theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} (h : Ready e m a 70 s) :
    Runs e m a s [quiet e 72,quiet e 73] := by
  let d := (put s 0 0).advancePC
  let f := d.setPC (ret e)
  have pd : d.pc = pcAt e 73 := advancePcAt (s := put s 0 0) (i := 72) h.pc
  have saved (k : Nat) (lo : 18 ≤ k) (up : k ≤ 30) : get d k = get e.state k := by
    simp only [d,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 0 < 18)),h.saved k lo up]
  have last : e.prog.evalInst retInst d = f := by
    rw [retStep,saved 30 (by decide) (by decide)]
    rfl
  have hit := fetch (s := d) (i := ⟨73,by decide⟩) ha.1 h.loaded pd
  change _ = some retInst at hit
  have done := DWalk.last (s := d) (prog := e.prog) (mkEv := e.mkEvent) h.running
    hit (by rfl) (by rw [last]; exact h.running)
  have obs : e.mkEvent retInst d = quiet e 73 := by
    rw [ha.1.mkEvent]
    exact Event.mk.injEq .. |>.mpr ⟨pd,h.sp,rfl,rfl⟩
  rw [last,obs] at done
  have endStep : Fragment e s d (quiet e 72) :=
    one (s := s) (i := ⟨72,by decide⟩) ha.1 h.loaded h.running h.pc rfl rfl
      (movZStep e.prog s 0 0) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩)
  refine ⟨f,endStep _ _ done,⟨⟨rfl,h.sp,?_,?_⟩,h.fp⟩,?_⟩
  · intro j lo up
    exact saved j (by omega) (by omega)
  · exact saved 18 (by decide) (by decide)
  · have hzero : get f 0 = 0 := by
      simp only [f,d,getPc,getNext,getPutSame _ 0 _ (by decide)]
    rw [hzero]
    exact h.copied.finish

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (footprint e a) ∧ (machine).returned e f ∧
      spec.result m a (get f 0).toNat f.mem.read8 ∧
      (∀ p, ¬spec.writable m a p → f.mem.read8 p = m p) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  let s1 := (put s0 9 560).advancePC
  let s2 := (put s1 10 0).advancePC
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt (s := put s0 9 560) at0
  have w0 : Fragment e s0 s1 (quiet e 0) :=
    one (s := s0) (i := ⟨0,by decide⟩) hi h.loaded h.running at0 rfl rfl
      (movZStep e.prog s0 9 560) (Event.mk.injEq .. |>.mpr ⟨at0,rfl,rfl,rfl⟩)
  have w1 : Fragment e s1 s2 (quiet e 1) :=
    one (s := s1) (i := ⟨1,by decide⟩) hi h.loaded h.running at1 rfl rfl
      (movZStep e.prog s1 10 0) (Event.mk.injEq .. |>.mpr ⟨at1,rfl,rfl,rfl⟩)
  have init : Ready e m a 0 s2 := by
    refine ⟨advancePcAt (s := put s1 10 0) (i := 1) at1,h.running,rfl,rfl,?_,h.loaded,?_,?_,?_,
      fun q hq => (h.writePerm q hq).2,initial a h.memory⟩
    · intro k lo up
      simp only [s2,s1,s0,getNext,getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18))]
    · simp (config := {decide := true}) only [s2,s1,s0,getNext,getPutOther]
      exact h.argRegs 0 (by simp [argsList])
    · simp (config := {decide := true}) only [s2,s1,getNext,getPutOther,getPutSame]
    · exact getPutSame s1 10 0 (by decide)
  have series (k n : Nat) (total : n+k = 70) (s : State) (ready : Ready e m a n s) :
      Runs e m a s (writes e a n k) := by
    induction k generalizing n s with
    | zero =>
      have : n = 70 := by omega
      subst n
      exact finish ha ready
    | succ k ih =>
      exact wordStep he ha n (by omega) ready _ (ih (n+1) (by omega))
  obtain ⟨f,walk,post⟩ := series 70 0 rfl s2 init
  exact ⟨f,w0 _ _ (w1 _ _ walk),post⟩

private theorem memWrite (e : Env) (a : Args) (n k : Nat) (total : n+k = 70) (x : DataAccess)
    (hx : x ∈ (writes e a n k).flatMap Event.accesses) :
    ∃ j, j < 70 ∧ x = ⟨true,addr (dst a+j*8),8⟩ := by
  induction k generalizing n with
  | zero => simp [writes,quiet] at hx
  | succ k ih =>
    simp only [writes,List.flatMap_cons,List.cons_append,List.nil_append,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact ⟨n,by omega,rfl⟩
    · exact ih (n+1) (by omega) hx

private theorem access (e : Env) {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w (footprint e a)) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,lt,rfl⟩ := memWrite e a 0 70 rfl x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  exact addr_within_sub he.outFits (by omega : j*8+8 ≤ 560) (List.mem_range.mp hb)

private theorem writesEq {e₁ e₂ : Env} (hp : SamePublic e₁ e₂) (a : Args) (k n : Nat) :
    writes e₁ a n k = writes e₂ a n k := by
  induction k generalizing n with
  | zero => simp [writes,quiet,pcAt,hp.1,hp.2.2.2.2.2.1]
  | succ k ih => simp only [writes,pcAt,hp.1,hp.2.2.2.2.2.1,ih]

theorem equal : spec.Equal .arm64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨t, walk, retOk, postOk, frame⟩ := execution e m a he ha
  refine ⟨⟨t, project e t (footprint e a), footprint e a, walk, rfl⟩, ?_⟩
  intro f run ex
  obtain ⟨trace, hw, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw walk
  refine ⟨⟨postOk, fun q hq => Or.inl (access e he true q hq),
    fun q hq => Or.inl (access e he false q hq), fun q hq _ _ => frame q hq,
    fun hn _ _ => (hn postOk.1).elim, fun _ => rfl, ?_, ?_, Nat.le_refl 74, rfl⟩, retOk⟩
  · intro c hc
    exact (List.not_mem_nil hc).elim
  · change stackUse e (footprint e a) ≤ 0
    apply Nat.le_of_eq
    apply stackUse_eq_zero_of_sp
    have aux (n k : Nat) : ∀ ev ∈ writes e a n k, ev.low = e.state.sp := by
      induction k generalizing n with
      | zero => simp [writes,quiet]
      | succ k ih => simp only [writes,List.forall_mem_cons]; exact ⟨trivial,ih (n+1)⟩
    exact List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_cons.mpr ⟨rfl,aux 0 70⟩⟩

theorem publicTrace : spec.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ run₁ run₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  have hw := writesEq hp a 70 0
  rcases hp with ⟨hb, hz, _, hk, _, hs, _⟩
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ a) = dataBytes e₂ w (footprint e₂ a) := by
    simp only [dataBytes, footprint, hw, quiet, pcAt, stack, image, hb, hz, hk, hs]
  exact ⟨hd false, hd true, rfl, rfl, rfl⟩

def controlExecution (e : Env) (f : State) (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace, DWalk e.prog e.mkEvent 0 e.state f trace ∧ pcs = trace.map Event.pc

abbrev ControlTrace := Lantern.Reference.UpgradeEmptyHeader.ControlTrace machine controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hp _ ex₁ ex₂
  obtain ⟨_, hw₁, _⟩ := execution e₁ m₁ a he₁ ha₁
  obtain ⟨_, hw₂, _⟩ := execution e₂ m₂ a he₂ ha₂
  obtain ⟨t₁, hx₁, rfl⟩ := ex₁
  obtain ⟨t₂, hx₂, rfl⟩ := ex₂
  rw [(DWalk.unique hx₁ hw₁).2, (DWalk.unique hx₂ hw₂).2]
  simp only [footprint, writesEq hp a 70 0, quiet, pcAt, hp.1, hp.2.2.2.2.2.1]

private def sampleArgs : Args := ⟨.mainnet, 0x2000038⟩
private def sampleBase : Lantern.Reference.Address := 0x37b040
private def sampleProg : Program := .ofWords sampleBase (words).toList
private def sampleData (_ : Lantern.Reference.Address) : BitVec 8 := 0
private def sampleMem : Arm64.Memory := {
  cells := fun p => if sampleBase.toNat ≤ p.toNat ∧ p.toNat < sampleBase.toNat + 296 then
    some (some Perm.rx, (sampleProg).code[(p - sampleBase).toNat]!)
    else some (some Perm.rw, sampleData p)
}
private def sampleEnv : Env := {
  state := {
    pc := sampleBase
    sp := 0x3000000
    regs := RegFile.empty.write 0 (addr sampleArgs.header)
    mem := (sampleMem)
    status := .Running
  }
  prog := (sampleProg)
  base := sampleBase
  textBytes := 296
  calleeName := fun _ => ""
  mkEvent := event
  stackBytes := 0
  entryOffset := 0
}

private theorem sampleLoaded : (sampleProg).CodeLoaded (sampleMem) := by
  unfold Program.CodeLoaded
  refine ⟨by decide, by decide, ?_⟩
  intro i hi
  change i < 296 at hi
  have hp : (sampleBase + addr i).toNat = 0x37b040 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show sampleBase.toNat = 0x37b040 from rfl,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hi' : (sampleBase + addr i - sampleBase).toNat = i := by
    rw [show sampleBase + addr i - sampleBase = addr i by bv_omega]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (sampleMem).cells (sampleBase + addr i) = some (some Perm.rx, (sampleProg).code[i]) := by
    simp only [sampleMem, hp, show sampleBase.toNat = 0x37b040 from rfl, hi']
    rw [ite_eq_left (by omega : 0x37b040 ≤ 0x37b040 + i ∧ 0x37b040 + i < 0x37b040 + 296),
      getElem!_pos (sampleProg).code i hi]
  change (sampleMem).read8 (sampleBase + addr i) = _ ∧ (sampleMem).perm (sampleBase + addr i) = some Perm.rx ∧
    (sampleMem).isLazyFree (sampleBase + addr i) = false
  simp [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] <;> exact ⟨rfl, rfl⟩

private theorem samplePerm (q : Lantern.Reference.Address) (hq : 0x37b040 + 296 ≤ q.toNat) :
    (sampleMem).canRead q 1 = true ∧ (sampleMem).canWrite q 1 = true := by
  have hc : (sampleMem).cells q = some (some Perm.rw, sampleData q) := by
    change (if 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 296 then _ else _) = _
    rw [ite_eq_right (by omega : ¬(0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 296))]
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
      | 0 => rfl
      | _ + 1 => change _ < 1 at hi; omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq h
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 560 at hq
      change 0x37b040 ≤ q.toNat ∧ q.toNat < 0x37b040 + 296 at h
      omega
    · intro q hq
      change 0x3000000 - 0 ≤ q.toNat ∧ q.toNat < 0x3000000 at hq
      omega
    · intro q hq
      exact False.elim hq
    · intro q hq
      change 0x2000038 ≤ q.toNat ∧ q.toNat < 0x2000038 + 560 at hq
      exact (samplePerm) q (by omega)

end Lantern.ARM64.UpgradeEmptyHeader
