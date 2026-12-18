import LanternProofs.NodeBodyItemStores
import LanternProofs.ARM64.lantern_node_body_item.Loop

namespace Lantern.Proofs.ARM64.lantern_node_body_item

open Lantern.Proofs.NodeBodyItem
open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

private theorem canRead4_of_canRead1 (m : Arm64.Memory) (base : BitVec 64)
    (h : ∀ j < 4, m.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m.canRead base 4 = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨allPerm_of_forall 4 fun j hj => ?_, allNoLazyFree_of_canRead1 4 h⟩
  have hj1 := h j hj
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hj1
  exact hj1.1

private theorem read32_toNat_eq_u32At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    (mem.read32 (addr a)).toNat = u32At m a := by
  have hAddr : ∀ j : Nat, addr a + BitVec.ofNat 64 j = addr (a + j) := fun j => by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod]
  have hb : ∀ j : Nat, (mem.read8 (addr a + BitVec.ofNat 64 j)).toNat = (byteAt m (a + j)).toNat :=
    fun j => by rw [hAddr j, hm, byteAt, UInt8.toNat_toBitVec]
  simp only [Arm64.Memory.read32, u32At, readLE]
  rw [bv8_append_toNat,bv8_append_toNat,bv8_append_toNat]
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  simp only [Nat.add_zero] at b0
  simp only [Nat.add_assoc, Nat.reduceAdd, b0, b1, b2, b3]
  omega

def read4 (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp,[⟨false,addr p,4⟩],none⟩

theorem eval32 (p : Program) (s : State) (dst : Nat) (d : Word)
    (ok : s.mem.canRead (get s 12 + d) 4 = true) :
    p.evalInst (load32 dst d) s = (put s dst ((s.mem.read32 (get s 12 + d)).zeroExtend 64)).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 12#5) + d) 4 = true at ok
  simp [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,checkRegSPAligned,
    evalAddrMode,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,argReg,ok,State.writeReg]
  <;> rfl

theorem read32Step (ha : admitted e m a) {i : Fin 74} (pos : At e s i.val)
    (dst : Nat) (d : Word) (p : Nat) (loc : get s 12 + d = addr p)
    (code : (instrs a.preset)[i.val]! = load32 dst d)
    (perm : ∀ j, j < 4 → readable m a (addr p + addr j)) :
    Fragment e s ((put s dst (addr (offset m p))).advancePC) [read4 e i.val p] := by
  have hc : s.mem.canRead (get s 12 + d) 4 = true := by
    rw [pos.frame.memory,loc]
    exact canRead4_of_canRead1 _ _ (fun j h => ha.2.readPerm _ (perm j h))
  apply fragmentStep (i := i) ha.1 (by rw [pos.frame.memory];exact ha.2.loaded)
    (pos.frame.running.trans ha.2.running) pos.pc (by rw [code];rfl) (by rw [code];rfl)
  · have value : (e.state.mem.read32 (addr p)).zeroExtend 64 = addr (offset m p) := by
      rw [offset_eq,← read32_toNat_eq_u32At _ _ ha.2.memory]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    unfold eval
    rw [code,eval32 _ _ _ _ hc,loc,pos.frame.memory,value]
  · rw [code]
    have obs : (event (load32 dst d) s).accesses = [⟨false,get s 12+d,4⟩] := by
      simp [event,dataAccesses,evalAddrMode,argReg,MemWidth.bytes]
      rfl
    exact Event.mk.injEq .. |>.mpr ⟨pos.pc,pos.frame.stack,obs.trans (by rw [loc]),rfl⟩

theorem plusStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .ADD (r d) (r a) (r b)) s =
      (put s d (get s a + get s b)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,addWithCarry64_false_res]

theorem minusStep (p : Program) (s : State) (d a b : Nat) :
    p.evalInst (regOp .SUB (r d) (r a) (r b)) s =
      (put s d (get s a - get s b)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,subResult]

theorem checkStep (p : Program) (s : State) (k : BitVec 12) :
    p.evalInst (checkLen k) s =
      (s.setPState (AddWithCarry64 (get s 9) (~~~(k.zeroExtend 64)) true).2).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,State.writeReg64]
  <;> rfl

theorem badStep (p : Program) (s : State) :
    p.evalInst bad s = (put s 0 (addr failure)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.writeReg]
  <;> rfl

theorem branchSmall (p : Program) (s : State) (d : Word) {x y : Nat}
    (hx : x < 2^64) (hy : y < 2^64)
    (f : s.pstate = (AddWithCarry64 (addr x) (~~~addr y) true).2) :
    p.evalInst (.bCond .CC d) s = if y ≤ x then s.advancePC else s.setPC (s.pc+d) := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds,f,subC,
    show (addr x).toNat = x from Nat.mod_eq_of_lt hx,show (addr y).toNat = y from Nat.mod_eq_of_lt hy]
  split <;> split <;> first | rfl | omega

theorem diff {x y : Nat} (hx : x < 2^64) (le : y ≤ x) :
    addr x - addr y = addr (x-y) := by
  have a : (addr x).toNat = x := Nat.mod_eq_of_lt hx
  have b : (addr y).toNat = y := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by change (addr y).toNat ≤ (addr x).toNat;omega),a,b,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem addImmStep (p : Program) (s : State) (dest src : Nat) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD (r dest) (r src) imm false) s =
      (put s dest (get s src + imm.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    addWithCarry64_false_res]

theorem branchHigh (p : Program) (s : State) (d : Word) {x y : Nat}
    (hx : x < 2^64) (hy : y < 2^64)
    (f : s.pstate = (AddWithCarry64 (addr x) (~~~addr y) true).2) :
    p.evalInst (.bCond .CS d) s = if x < y then s.advancePC else s.setPC (s.pc+d) := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds,f,subC,
    show (addr x).toNat = x from Nat.mod_eq_of_lt hx,show (addr y).toNat = y from Nat.mod_eq_of_lt hy]
  split <;> split <;> first | rfl | omega

theorem zeroBranch (p : Program) (s : State) (d : Word) (k : Nat) {x : Nat}
    (hx : x < 2^64) (h : get s k = addr x) :
    p.evalInst (.cbz .W64 false (r k) d) s =
      if x ≠ 0 then s.advancePC else s.setPC (s.pc+d) := by
  have eq : get s k = 0 ↔ x = 0 := by
    rw [h,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx]
    rfl
  by_cases z : get s k = 0 <;>
    simp [Program.evalInst,execInstWithSvc,State.readReg,← eq,z,show s.readReg64 (r k) = get s k from rfl]

theorem shrinkStep (p : Program) (s : State) :
    p.evalInst shrink s = (put s 14 (get s 11 >>> (2:Nat))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, evalBitfield,
    show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl]
  <;> rfl

theorem copyStep (p : Program) (s : State) :
    p.evalInst (regOp .ADD (r 15) (r 9) .xzr) s = (put s 15 (get s 9)).advancePC := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,
    State.readReg64,AddWithCarry64]
  <;> rfl

def trace18 (e : Env) (_ : Lantern.Reference.Memory) (_ : Args) :=
  [quietEvent e 65, quietEvent e 66]

def trace17 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 64] ++ trace18 e m a

def trace16 (e : Env) (_ : Lantern.Reference.Memory) (_ : Args) :=
  [quietEvent e 61, quietEvent e 62, quietEvent e 63]

def trace15 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 59, quietEvent e 60] ++
  if hi m a ≤ extent m a then trace16 e m a else []

def trace14 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 57, quietEvent e 58] ++
  if lo m a ≤ hi m a then trace15 e m a else []

def trace13 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 47, quietEvent e 48, quietEvent e 49,
   quietEvent e 50, read4 e 51 (item m a), quietEvent e 52,
   quietEvent e 53, quietEvent e 54, quietEvent e 55] ++
  (if index m a + 1 < entries m a then [read4 e 56 (item m a+4)] else []) ++ trace14 e m a

def trace12 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 44 (a.query+8), quietEvent e 45, quietEvent e 46] ++
  if index m a < entries m a then trace13 e m a else trace18 e m a

def trace11 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 40, quietEvent e 41, quietEvent e 42,
   quietEvent e 43] ++
  if table m a ≤ entries m a * 4 then trace12 e m a else []

def trace10 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 38, quietEvent e 39] ++
  if entries m a ≠ 0 then trace11 e m a else []

def trace9 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 34, read4 e 35 (base m a), quietEvent e 36,
   quietEvent e 37] ++
  if table m a ≤ extent m a then trace10 e m a else []

def trace8 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 32, quietEvent e 33] ++
  if 4 ≤ extent m a then trace9 e m a else []

def trace7 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 29, quietEvent e 30, quietEvent e 31] ++
  if extent m a ≠ 0 then trace8 e m a else trace17 e m a

def trace6 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 27, quietEvent e 28] ++
  if limit m a ≤ bodyLen m a then trace7 e m a else []

def trace5 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 20 a.query, quietEvent e 21, quietEvent e 22,
   read4 e 23 (directory m a+204), read4 e 24 (directory m a+208), quietEvent e 25,
   quietEvent e 26] ++
  if first m a ≤ limit m a then trace6 e m a else []

def trace4 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 16, quietEvent e 17, quietEvent e 18,
   quietEvent e 19] ++
  if 216 ≤ bodyLen m a then trace5 e m a else []

def trace3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 11, quietEvent e 12, read4 e 13 (a.view+msgPos m a+80),
   quietEvent e 14, quietEvent e 15] ++
  if inner m a ≤ rest m a then trace4 e m a else []

def trace2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 8, quietEvent e 9, quietEvent e 10] ++
  if 88 ≤ rest m a then trace3 e m a else []

def trace1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 4, read4 e 5 (payload m a), quietEvent e 6,
   quietEvent e 7] ++
  if message m a ≤ count m a then trace2 e m a else []

def trace0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 0 (a.view+16), readEvent e 1 (a.view+8), quietEvent e 2,
   quietEvent e 3] ++
  if 184 ≤ count m a then trace1 e m a else []

def prefixTrace := trace0

def Outcome (e : Env) (m : Lantern.Reference.Memory) (a : Args) (t : State) :=
  (Valid m a ∧ At e t 67 ∧ get t 14 = addr (total m a) ∧ get t 10 = addr (position m a) ∧
    get t 9 = addr (length m a)) ∨ (¬Valid m a ∧ At e t 72)

end Lantern.Proofs.ARM64.lantern_node_body_item
