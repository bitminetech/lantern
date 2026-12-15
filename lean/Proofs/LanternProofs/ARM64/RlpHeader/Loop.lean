import LanternProofs.ARM64.RlpHeader.Execution

namespace Lantern.Proofs.ARM64.RlpHeader

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RlpHeader
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {forward : Bool}

abbrev kept (k : Nat) : Prop := k = 1 ∨ (18 ≤ k ∧ k ≤ 30)

structure CoreFrame (e : Env) (s : State) : Prop where
  code : e.prog.CodeLoaded s.mem
  write : ∀ q, e.state.mem.canWrite q 1 = true → s.mem.canWrite q 1 = true
  stack : s.sp = e.state.sp
  running : s.status = e.state.status
  float : floatingState s = floatingState e.state
  regs : ∀ k, kept k → get s k = get e.state k

@[simp] theorem getPutSame (s : State) (k : Nat) (v : Word)
    (h : BitVec.ofNat 5 k ≠ 31#5) : get (put s k v) k = v :=
  writeReg64_readReg64_same _ _ h _

@[simp] theorem getPutOther (s : State) (k l : Nat) (v : Word)
    (h : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l) : get (put s l v) k = get s k :=
  writeReg64_readReg64_diff _ _ _ _ h

@[simp] theorem getNext (s : State) (k : Nat) : get s.advancePC k = get s k := by
  unfold get r State.advancePC
  rfl
@[simp] theorem getPc (s : State) (k : Nat) (pc : Word) : get (s.setPC pc) k = get s k := by
  unfold get r State.setPC
  rfl
@[simp] theorem getFlags (s : State) (k : Nat) (ps : PState) :
    get (s.setPState ps) k = get s k := by
  unfold get r State.setPState
  rfl

namespace CoreFrame

theorem put {e : Env} {s : State} (h : CoreFrame e s) {d : Nat} (hd : d ≠ 1 ∧ d < 18) (value : Word) :
    CoreFrame e (RlpHeader.put s d value) := by
  refine ⟨h.code, h.write, h.stack, h.running, h.float, ?_⟩
  intro k saved
  rw [getPutOther, h.regs _ saved]
  intro equal
  have x := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat] at x
  rw [Nat.mod_eq_of_lt (by unfold kept at saved; omega),
    Nat.mod_eq_of_lt (by omega)] at x
  unfold kept at saved
  omega

theorem next {e : Env} {s : State} (h : CoreFrame e s) : CoreFrame e s.advancePC :=
  ⟨h.code, h.write, h.stack, h.running, h.float, h.regs⟩

theorem flags {e : Env} {s : State} (h : CoreFrame e s) (p : PState) :
    CoreFrame e (s.setPState p) :=
  ⟨h.code, h.write, h.stack, h.running, h.float, h.regs⟩

theorem jump {e : Env} {s : State} (h : CoreFrame e s) (pc : Word) :
    CoreFrame e (s.setPC pc) :=
  ⟨h.code, h.write, h.stack, h.running, h.float, h.regs⟩

end CoreFrame

def pcAt (e : Env) (i : Nat) : Word := e.base + addr (4 * i)

def quietEvent (e : Env) (i : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [], none⟩

def Fragment (e : Env) (s t : State) (log : List Event) : Prop :=
  ∀ f tail, DWalk e.prog e.mkEvent 0 t f tail → DWalk e.prog e.mkEvent 0 s f (log ++ tail)

theorem fragmentEmpty (e : Env) (s : State) : Fragment e s s [] :=
  fun _ _ suffix => suffix

theorem fragmentAppend {e : Env} {s t u : State} {a b : List Event}
    (pre : Fragment e s t a) (post : Fragment e t u b) : Fragment e s u (a ++ b) := by
  intro f tail rest
  simpa only [List.append_assoc] using pre _ _ (post _ _ rest)

theorem fragmentStep {e : Env} {s t : State} {i : Fin 19} {ev : Event}
    {p : Bool} (hm : Match e p) (loaded : e.prog.CodeLoaded s.mem) (running : s.status = .Running)
    (pc : s.pc = pcAt e i.val) (ret : isReturn (instrs p)[i.val]! = false)
    (call : isCall (instrs p)[i.val]! = false)
    (sem : eval p e.prog i.val s = t) (observe : event (instrs p)[i.val]! s = ev) :
    Fragment e s t [ev] := by
  intro f tail rest
  have one := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := tail)
    running (fetch hm loaded pc) ret call
  change e.prog.evalInst (instrs p)[i.val]! s = t at sem
  rw [sem] at one
  have recording : e.mkEvent (instrs p)[i.val]! s = ev := by rw [hm.event, observe]
  rw [recording] at one
  exact one rest

theorem quietStep {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {i : Fin 19}
    (ha : admitted forward e m a) (frame : CoreFrame e s) (pc : s.pc = pcAt e i.val)
    (ret : isReturn (instrs forward)[i.val]! = false) (call : isCall (instrs forward)[i.val]! = false)
    (sem : eval forward e.prog i.val s = t)
    (obs : (event (instrs forward)[i.val]! s).accesses = [] ∧ (event (instrs forward)[i.val]! s).target = none) :
    Fragment e s t [quietEvent e i.val] := by
  apply fragmentStep ha.1 frame.code
    (frame.running.trans ha.2.running) pc ret call sem
  exact Event.mk.injEq .. |>.mpr ⟨pc, frame.stack, obs⟩

theorem advancePcAt {e : Env} {i : Nat} {s : State} (pc : s.pc = pcAt e i) :
    s.advancePC.pc = pcAt e (i + 1) := by
  simp only [State.advancePC, pc, pcAt, Nat.mul_add]
  change e.base + addr (4 * i) + addr 4 = e.base + addr (4 * i + 4)
  rw [show addr (4 * i + 4) = addr (4 * i) + addr 4 from BitVec.ofNat_add .., BitVec.add_assoc]

theorem pcForward {e : Env} {i j : Nat} {s : State}
    (hpc : s.pc = pcAt e i) (off : Word)
    (distance : addr (4*i) + off = addr (4*j)) :
    (s.setPC (s.pc + off)).pc = pcAt e j := by
  simp only [State.setPC, hpc, pcAt, BitVec.add_assoc, distance]

structure At (e : Env) (s : State) (idx : Nat) : Prop where
  frame : CoreFrame e s
  pc : s.pc = pcAt e idx

namespace At

theorem next {e : Env} {s : State} {i : Nat} (a : At e s i) : At e s.advancePC (i+1) :=
  ⟨a.frame.next, advancePcAt a.pc⟩

theorem write {e : Env} {s : State} {i d : Nat} (a : At e s i) (hd : d ≠ 1 ∧ d < 18) (v : Word) :
    At e (put s d v) i := ⟨a.frame.put hd v, a.pc⟩

theorem flags {e : Env} {s : State} {i : Nat} (a : At e s i) (ps : PState) :
    At e (s.setPState ps) i := ⟨a.frame.flags ps, a.pc⟩

theorem movePc {e : Env} {s : State} {i j : Nat} (a : At e s i) (d : Word)
    (delta : addr (4*i) + d = addr (4*j)) :
    At e (s.setPC (s.pc + d)) j := ⟨a.frame.jump _, pcForward a.pc d delta⟩

end At

def readEvent (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [⟨false, addr p, 8⟩], none⟩

private theorem wordValue (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted forward e m a) (p : Nat) :
    e.state.mem.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At _ _ ha.2.memory, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (DbSize.u64At_lt m p)]

theorem readPerm {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted forward e m a) {base len off : Nat} (fits : Fits base len)
    (within : off + 8 ≤ len) (allowed : ∀ p, Within base len p → readable m a p) :
    e.state.mem.canRead (addr (base + off)) 8 = true :=
  canRead8_of_canRead1 _ _ (fun _j hj => ha.2.readPerm _ (allowed _ (addr_within_sub fits within hj)))

private theorem viewArg {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted forward e m a) : get e.state 0 = addr a.view :=
  ha.2.argRegs 0 (by simp [argsList])

theorem readWordStep {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted forward e m a) {i : Fin 19} {s : State} (pos : At e s i.val)
    (same : s.mem = e.state.mem) (ptr : get s 0 = addr a.view) {reg off : Nat} (code : (instrs forward)[i.val]! = load reg (addr off))
    (perm : e.state.mem.canRead (addr (a.view + off)) 8 = true) :
    Fragment e s ((put s reg (addr (u64At m (a.view + off)))).advancePC)
      [readEvent e i.val (a.view + off)] := by
  have location : get s 0 + addr off = addr (a.view + off) := by
    rw [ptr]
    exact (BitVec.ofNat_add ..).symm
  have permission : s.mem.canRead (get s 0 + addr off) 8 = true := by
    rwa [same, location]
  apply fragmentStep (i := i) ha.1 pos.frame.code
    (pos.frame.running.trans ha.2.running) pos.pc (by rw [code]; rfl) (by rw [code]; rfl)
  · unfold eval
    rw [code, loadStep _ _ _ _ permission, location, same, wordValue _ _ _ ha]
  · rw [code]
    have observation : (event (load reg (addr off)) s).accesses =
        [⟨false, get s 0 + addr off, 8⟩] := by
      simp [event, dataAccesses, evalAddrMode, argReg, MemWidth.bytes]
      rfl
    exact Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.frame.stack, observation.trans (by rw [location]), rfl⟩

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

private theorem storeStep (p : Program) (s : State) (src : Nat) (off : BitVec 64)
    (hc : s.mem.canWrite (get s 1 + off) 8 = true) :
    p.evalInst (.str .X64 (r src) (.Offset (r 1) off)) s =
      (s.setMem (s.mem.write64 (get s 1 + off) (get s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr (BitVec.ofNat 5 1)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

private theorem codeAfterStore {e : Env} {p : Bool} (h : Match e p) {mem : Arm64.Memory} {out : Nat}
    (hf : Fits out 8) (v : BitVec 64) (apart : ∀ p, Within out 8 p → ¬image e p)
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write64 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 76 := by
    rw [h.program, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.program, program]; rfl
  have hout : ¬Within out 8 (e.prog.base + addr i) := fun hw => by
    apply apart _ hw
    rw [hbase, hsize] at hfit
    have hi' : i < 76 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write64_outside _ out hf v _ hout]
  · rwa [perm_write64]
  · exact isLazyFree_write64_false _ _ _ _ hl

private theorem codeAfterByte {e : Env} {p : Bool} (h : Match e p) {mem : Arm64.Memory} {out : Nat}
    (v : BitVec 8) (apart : ¬image e (addr out))
    (hc : e.prog.CodeLoaded mem) : e.prog.CodeLoaded (mem.write8 (addr out) v) := by
  rw [Program.CodeLoaded] at hc ⊢
  obtain ⟨hal, hfit, hcells⟩ := hc
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hread, hp, hl⟩ := hcells i hi
  have hsize : e.prog.code.length = 76 := by
    rw [h.program, program, ofWords_code_length]
    cases p <;> decide
  have hbase : e.prog.base = e.base := by rw [h.program, program]; rfl
  have hout : e.prog.base + addr i ≠ addr out := fun hw => by
    apply apart
    rw [← hw]
    rw [hbase, hsize] at hfit
    have hi' : i < 76 := hsize ▸ hi
    unfold image Within
    rw [h.size, hbase, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rwa [read8_write8_ne _ v hout]
  · rwa [perm_write8]
  · exact isLazyFree_write8_false _ _ _ _ hl

def written (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.state.sp,[⟨true,addr p,8⟩],none⟩

theorem saveWord (he : Entry m a) (ha : admitted forward e m a) {i : Fin 19}
    (h : At e s i.val) (src d : Nat) (op : (instrs forward)[i.val]! = storeWord src d)
    (le : d+8 ≤ 24) (v : Nat) (lt : v < 2^64) (val : get s src = addr v) :
    ∃ t, At e t (i.val+1) ∧ (∀ k, get t k = get s k) ∧
      Store s.mem.read8 t.mem.read8 (a.out+d) v ∧ Fragment e s t [written e i.val (a.out+d)] := by
  have ptr : get s 1 = addr a.out :=
    (h.frame.regs _ (by decide)).trans (ha.2.argRegs 1 (by simp [argsList]))
  have loc : get s 1 + addr d = addr (a.out+d) := by rw [ptr];exact (BitVec.ofNat_add ..).symm
  have fit := outFit he le
  have perm : s.mem.canWrite (get s 1 + addr d) 8 = true := by
    rw [loc]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => h.frame.write _ (ha.2.writePerm _ (inWord he le hj)).2)
  let post := s.mem.write64 (addr (a.out+d)) (addr v)
  let t := (s.setMem post).advancePC
  have step : eval forward e.prog i.val s = t := by
    unfold eval
    rw [op,storeWord,storeStep _ _ _ _ perm,loc,val]
  have obs : event (instrs forward)[i.val]! s = written e i.val (a.out+d) := by
    rw [op]
    refine Event.mk.injEq .. |>.mpr ⟨h.pc,h.frame.stack,?_,rfl⟩
    change [DataAccess.mk true (get s 1 + addr d) 8] = _
    rw [loc]
  have w := fragmentStep (i := i) ha.1 h.frame.code (h.frame.running.trans ha.2.running) h.pc (by rw [op];rfl) (by rw [op];rfl) step obs
  have T : At e t (i.val+1) := by
    refine ⟨⟨codeAfterStore ha.1 fit (addr v) (fun q hw => ha.2.dataApart q (inOut le q hw)) h.frame.code,
      ?_,h.frame.stack,h.frame.running,h.frame.float,h.frame.regs⟩,advancePcAt (s := s.setMem post) h.pc⟩
    intro q hw
    change post.canWrite q 1 = true
    simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using h.frame.write q hw
  exact ⟨t,T,fun _ => rfl,⟨⟨lt,(readLE_write64 s.mem _ (addr v) fit).trans (Nat.mod_eq_of_lt lt)⟩,
    read8_write64_outside s.mem _ fit (addr v)⟩,w⟩

def byteEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.state.sp,[⟨true,addr p,1⟩],none⟩

theorem storeByteStep (p : Program) (s : State) (src : Nat)
    (hc : s.mem.canWrite (get s 12) 1 = true) :
    p.evalInst (storeByte src) s =
      (s.setMem (s.mem.write8 (get s 12) ((get s src).setWidth 8))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 12#5)) 1 = true at hc
  simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  <;> rfl

theorem saveByte (he : Entry m a) (ha : admitted forward e m a) {i : Fin 19}
    (h : At e s i.val) (src : Nat) (op : (instrs forward)[i.val]! = storeByte src)
    {j v : Nat} (le : j ≤ 8) (ptr : get s 12 = addr (port a j)) (val : get s src = addr v) :
    ∃ t, At e t (i.val+1) ∧ (∀ k, get t k = get s k) ∧
      ByteStore s.mem.read8 t.mem.read8 (port a j) (UInt8.ofNat v) ∧
      Fragment e s t [byteEvent e i.val (port a j)] := by
  have hw := inPort he le
  have perm : s.mem.canWrite (get s 12) 1 = true := by
    rw [ptr];exact h.frame.write _ (ha.2.writePerm _ hw).2
  let x := (UInt8.ofNat v).toBitVec
  let post := s.mem.write8 (addr (port a j)) x
  let t := (s.setMem post).advancePC
  have step : eval forward e.prog i.val s = t := by
    unfold eval
    rw [op,storeByteStep _ _ _ perm,ptr,val]
    have eq : (addr v).setWidth 8 = x := by
      change (BitVec.ofNat 64 v).setWidth 8 = BitVec.ofNat 8 v
      rw [← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
        Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^64)]
    rw [eq]
  have obs : event (instrs forward)[i.val]! s = byteEvent e i.val (port a j) := by
    rw [op]
    refine Event.mk.injEq .. |>.mpr ⟨h.pc,h.frame.stack,?_,rfl⟩
    change [DataAccess.mk true (get s 12 + 0#64) 1] = _
    rw [BitVec.add_zero,ptr]
  refine ⟨t,⟨⟨codeAfterByte ha.1 x (ha.2.dataApart _ hw) h.frame.code,?_,h.frame.stack,
    h.frame.running,h.frame.float,h.frame.regs⟩,advancePcAt (s := s.setMem post) h.pc⟩,
    fun _ => rfl,⟨read8_write8_eq ..,fun _ hn => read8_write8_ne _ _ hn⟩,
    fragmentStep (i := i) ha.1 h.frame.code (h.frame.running.trans ha.2.running) h.pc
      (by rw [op];rfl) (by rw [op];rfl) step obs⟩
  intro q ok
  change post.canWrite q 1 = true
  simpa only [post,Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write8] using h.frame.write q ok


end Lantern.Proofs.ARM64.RlpHeader
