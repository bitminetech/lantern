import LanternProofs.ARM64.ProduceSlashed.Leave

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i p : Nat}
  {z : Record} {rs : List Record}

structure LiveMem (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : Arm64.Memory) : Prop where
  ok : MemRel e b
  frame : ∀ q, ¬stack e q → ¬Within a.out 8 q → b.read8 q = m q
  saved : ∀ n k, Saved e n k → b.read64 (slot e n) = value e.state k

theorem LiveMem.input (ha : admitted e m a) (he : Entry m a) {b} (h : LiveMem e m a b) :
    Input a m b.read8 :=
  ⟨fun q hr => h.frame q (fun hs => (ha.2.stackApart q hs).2.1 hr) (he.outside hr)⟩

theorem LiveMem.store (ha : admitted e m a) (he : Entry m a) {b} (h : LiveMem e m a b)
    (w : BitVec 64) : LiveMem e m a (b.write64 (addr a.out) w) := by
  refine ⟨h.ok.write ha he.outFit w (fun q hq h' => ha.2.dataApart q h' hq)
    (fun q hq => (ha.1.apart q hq).2), fun q hs hw =>
      (read8_write64_outside _ _ he.outFit _ _ hw).trans (h.frame q hs hw), ?_⟩
  intro n k hnk
  refine Eq.trans ?_ (h.saved n k hnk)
  apply read64_eq_of_read8_eq
  intro j hj
  exact read8_write64_outside _ _ he.outFit _ _
    (ha.2.stackApart _ (stackWordByte ha n j (savedBound hnk) hj)).2.2

theorem LiveMem.canLoad (ha : admitted e m a) {b} (h : LiveMem e m a b)
    (sp : Span a p 8) : b.canRead (addr p) 8 = true :=
  wordCanRead _ _ _ h.ok.perm h.ok.lazy fun _ hj => ha.2.readPerm _ (sp.add hj)

theorem LiveMem.load (ha : admitted e m a) (he : Entry m a) {b} (h : LiveMem e m a b)
    (sp : Span a p 8) : b.read64 (addr p) = addr (u64At m p) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At b b.read8 (fun _ => rfl), (h.input ha he).word sp,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt m p)]

structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (i : Nat) : Prop where
  pc : s.pc = e.base + addr (4*i)
  live : s.status = .Running
  sp : s.sp = low e
  fp : floatingState s = floatingState e.state
  x18 : value s 18 = value e.state 18
  memory : LiveMem e m a s.mem

theorem Ready.write (h : Ready e m a s i) (d : Nat) (w : BitVec 64) (hd : d < 31) (ne : 18 ≠ d) :
    Ready e m a (put s d w) (i+1) := by
  refine ⟨pcNext h.pc,h.live,?_,h.fp,(putOther _ _ _ _ (by omega) (by decide) ne).trans h.x18,h.memory⟩
  exact h.sp

abbrev flags (s : State) (x y : BitVec 64) :=
  (s.setPState (AddWithCarry64 x (~~~y) true).2).advancePC

theorem Ready.flags (h : Ready e m a s i) (x y : BitVec 64) :
    Ready e m a (ProduceSlashed.flags s x y) (i+1) :=
  ⟨pcNext h.pc,h.live,h.sp,h.fp,h.x18,h.memory⟩

theorem Ready.jump (h : Ready e m a s i) (off : BitVec 64) {j : Nat}
    (hj : addr (4*i) + off = addr (4*j)) :
    Ready e m a (s.setPC (s.pc+off)) j :=
  ⟨by change s.pc + off = _;rw [h.pc,BitVec.add_assoc,hj],h.live,h.sp,h.fp,h.x18,h.memory⟩

theorem Ready.follow (h : Ready e m a s i) : Ready e m a s.advancePC (i+1) :=
  ⟨pcNext h.pc,h.live,h.sp,h.fp,h.x18,h.memory⟩

structure Core (s : State) (a : Args) (p : Nat) (rs : List Record) : Prop where
  idx : value s 19 = addr a.index
  ptr : value s 20 = addr p
  rem : value s 21 = addr (used rs)
  out : value s 22 = addr a.out

def quiet (e : Env) (i : Nat) := frameEvent e i []
def rwEvent (e : Env) (i : Nat) (wr : Bool) (p : Nat) := frameEvent e i [⟨wr,addr p,8⟩]
abbrev rd (e : Env) (i p : Nat) := rwEvent e i false p

open Lantern.Proofs.ARM64.lantern_app_store_slot (get cmpStep subZ addRegStep subRegStep)

theorem loadField (p : Program) (s : State) (dst base : Nat) (off : BitVec 64)
    (hc : s.mem.canRead (get s base + off) 8 = true) :
    p.evalInst (field dst base off) s =
      put s dst (s.mem.read64 (get s base + off)) := by
  change s.mem.canRead (s.readReg64 (.gpr (BitVec.ofNat 5 base)) + off) 8 = true at hc
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, argReg, hc]
  rfl

theorem storeStep (p : Program) (s : State)
    (hc : s.mem.canWrite (get s 22) 8 = true) :
    p.evalInst (.str .X64 (r 9) (.Offset (r 22) 0)) s = (s.setMem (s.mem.write64 (get s 22) (get s 9))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 22#5)) 8 = true at hc
  simp [Program.evalInst,  execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
    evalAddrMode, AddrMode.baseReg, MemWidth.bytes, Memory.writeSized, argReg, hc]
  rfl

theorem copyStep (p : Program) (s : State) (dst src : Nat) :
    p.evalInst (copyReg dst src) s = put s dst (get s src) := by
  simp [Program.evalInst,copyReg,execInstWithSvc,shiftVal,shift64,evalLogical,show s.readReg64 .xzr = 0#64 from rfl,State.readReg,State.writeReg]
  <;> rfl


theorem loadInput (ha : admitted e m a) (he : Entry m a) (h : Ready e m a s i)
    (d b : Nat) (o : BitVec 64) (sp : Span a p 8)
    (loc : value s b + o = addr p)
    (code : instructions[i]! = field d b o) (hi : i < words.size) :
    Prefix e s (put s d (addr (u64At m p))) [rd e i p] := by
  refine stepAt ha.1 h.live h.memory.ok.loaded h.pc hi code rfl rfl ?_ ?_
  · change Event.mk s.pc s.sp [⟨false,value s b+o,8⟩] none = _
    rw [h.pc,h.sp,loc];rfl
  · change get s b + o = _ at loc
    rw [loadField _ _ _ _ _ (by rw [loc];exact h.memory.canLoad ha sp), loc, h.memory.load ha he sp]

theorem plus23 (prog : Program) (s : State) :
    prog.evalInst (immOp .ADD 10 10 23) s = put s 10 (value s 10 + 23) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg, addWithCarry64_false_res,put,value]
  <;> rfl

theorem cmpImm (prog : Program) (s : State) (v : BitVec 12) :
    prog.evalInst (cmpK v) s = flags s (value s 9) (v.zeroExtend 64) := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg,
    State.readReg,State.writeReg64,cmpK,flags,value]
  <;> rfl

theorem cbz (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 false (r d) off) s =
      if value s d = 0 then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq,value]

theorem cbnz (prog : Program) (s : State) (d : Nat) (off : BitVec 64) :
    prog.evalInst (.cbz .W64 true (r d) off) s =
      if value s d = 0 then s.advancePC else s.setPC (s.pc + off) := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, beq_iff_eq,value]

theorem neStep (prog : Program) (s : State) (x y off : BitVec 64) :
    prog.evalInst (.bCond .NE off) (flags s x y) =
      if x = y then (flags s x y).advancePC else (flags s x y).setPC ((flags s x y).pc+off) := by
  rw [Lantern.Proofs.ARM64.lantern_app_store_slot.conditionNe]
  change (if (AddWithCarry64 x (~~~y) true).2.z = false then _ else _) = _
  rw [subZ]
  split <;> split <;> first | rfl | simp_all <;> bv_omega

theorem eqStep (prog : Program) (s : State) (x y off : BitVec 64) :
    prog.evalInst (.bCond .EQ off) (flags s x y) =
      if x = y then (flags s x y).setPC ((flags s x y).pc+off) else (flags s x y).advancePC := by
  change (if (AddWithCarry64 x (~~~y) true).2.z then _ else _) = _
  rw [subZ]
  split <;> split <;> first | rfl | simp_all <;> bv_omega

@[simp] theorem vf (b : State) (x y : BitVec 64) (k : Nat) :
    value (flags b x y) k = value b k := rfl
@[simp] theorem vn (b : State) (k : Nat) : value b.advancePC k = value b k := rfl
@[simp] theorem vj (b : State) (t : BitVec 64) (k : Nat) : value (b.setPC t) k = value b k := rfl

end Lantern.ARM64.ProduceSlashed
