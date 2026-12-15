import LanternProofs.RISCV64.lantern_node_aggregate.Loop

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_aggregate

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeAggregate Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def readEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [⟨false, addr p, 8⟩], none⟩
theorem initialCore {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a) :
    Core a.preset e e.sail e.cpu :=
  ⟨ha.1.board ▸ ha.2.1.board, ha.1.view ▸ ha.2.1.view, fun _ _ => rfl, ha.1.placed ▸ ha.2.1.placed,
    fun _ => rfl, fun _ _ => rfl⟩

theorem alignedWord (base off : Nat) (hfit : Fits (base+off) 8)
    (hal : base % 8 = 0) (hoff : off % 8 = 0) : (addr (base+off)).toNat % 8 = 0 := by
  unfold Fits at hfit
  have hword : base + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hword, Nat.add_mod, hal, hoff]

theorem loadWord {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 31}
    (pos : At a.preset e m s i.val) (view : get s 10 = addr a.view) (dst off : Nat) (imm : BitVec 12)
    (shown : atIns a.preset i.val = load (BitVec.ofNat 5 dst) imm)
    (encoded : imm.signExtend 64 = addr off)
    (fits : off+8 ≤ 24) (hal : off % 8 = 0)
    (allowed : ∀ j < 8, readable ref a (addr (a.view+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At a.preset e n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off)))) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off))))
        [readEvent e i.val (a.view+off)] := by
  have location : s.reg 10 + imm.signExtend 64 = addr (a.view+off) := by
    rw [encoded, show s.reg 10 = get s 10 from rfl, view]
    exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [location, show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (by have := he.capacity;have := he.header;omega)
  have fit := headerFit he fits
  have perm : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [location]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (allowed j hj))
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    retireLoad m s pos.core.agrees pos.core.board _ imm win
      (location.symm ▸ alignedWord _ _ fit he.viewAligned hal) perm
  let t := aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.view+off)))
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [shown]
    change aluCpu s _ (read64Mem s.mem (s.reg 10 + imm.signExtend 64)) = t
    rw [location]
    have memory : s.mem = ref := by
      funext q
      exact (pos.core.imageMemory q).trans (ha.2.1.memory q)
    rw [memory, read64Mem_eq_ofNat_u64At ref _ fit]
  have heval : (retireScalar 4 (atIns a.preset i.val)).run m = .ok true n := by rwa [shown]
  have hagrees : StateAgrees e.canRead n t := by rw [← sem, shown]; exact agrees
  have memorySame : t.mem = s.mem := by simp [t, aluCpu]
  have hkept : ∀ r, kept r → t.reg r = s.reg r := by
    intro r hr
    have ne : r ≠ BitVec.ofNat 5 dst := fun eq => dead (eq ▸ hr)
    exact getAluOther s r (BitVec.ofNat 5 dst) _ ne
  refine ⟨n, ⟨⟨board, hagrees, pos.core.sys.trans sys, memorySame.symm ▸ pos.core.placed,
    fun q => (congrFun memorySame q).trans (pos.core.imageMemory q),
    fun r hr => (hkept r hr).trans (pos.core.keptReg r hr)⟩, ?_⟩, ?_⟩
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · refine fragmentStep pos heval (by rw [shown]; rfl) sem.symm hagrees ?_
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [shown]
    change [DataAccess.mk false (s.reg 10 + imm.signExtend 64) 8] = _
    rw [location]

theorem readOffsetNat (m : Lantern.Reference.Memory) (a : Nat) (hfit : Fits a 4) :
    (read32Mem m (addr a)).toNat = u32At m a := by
  have h1 : ∀ k < 4, addr a + BitVec.ofNat 64 k = addr (a + k) := fun k _ =>
    addr_add_nat a k (by unfold Fits at hfit; omega)
  have hb : ∀ k, (m (addr (a + k))).toNat < 256 := fun k => (m _).isLt
  have hor : ∀ x y : Nat, y < 256 → (x <<< 8) ||| y = 256 * x + y := by
    intro x y hy
    rw [Nat.shiftLeft_eq, show x * 2 ^ 8 = 256 * x by omega]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_or]
    by_cases hk : k < 8
    · have h256 : (256 : Nat) = 2 ^ (8 - k) * 2 ^ k := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h256x : 256 * x = (2 ^ (8 - k) * x) * 2 ^ k := by
        rw [h256]; exact Nat.mul_right_comm _ _ _
      have heq8k : 8 - k = (8 - k - 1) + 1 := by omega
      have hpow : 2 ^ (8 - k) = 2 * 2 ^ (8 - k - 1) := by
        calc 2 ^ (8 - k) = 2 ^ ((8 - k - 1) + 1) := congrArg (2 ^ ·) heq8k
          _ = 2 ^ (8 - k - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (8 - k - 1) := Nat.mul_comm _ _
      have h0 : (256 * x).testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h256x,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), hpow, Nat.mul_assoc]
        simp [Nat.mul_mod_right]
      have h1' : (256 * x + y).testBit k = y.testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hadd : 256 * x + y = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by
          calc 256 * x + y = y + 256 * x := Nat.add_comm _ _
            _ = y + (2 ^ (8 - k) * x) * 2 ^ k := by rw [h256x]
            _ = y + ((2 * 2 ^ (8 - k - 1)) * x) * 2 ^ k := by rw [hpow]
            _ = y + (2 * (2 ^ (8 - k - 1) * x)) * 2 ^ k := by rw [Nat.mul_assoc 2 _ x]
        rw [hadd, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        simp [Nat.add_mul_mod_self_left]
      rw [h0, h1', Bool.false_or]
    · have hy8 : y < 2 ^ 8 := hy
      have hpow_le : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : y < 2 ^ k := Nat.lt_of_lt_of_le hy8 hpow_le
      have hyk : y.testBit k = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
      have h8k : 2 ^ k = 2 ^ 8 * 2 ^ (k - 8) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv0 : 256 * x / 2 ^ k = x / 2 ^ (k - 8) := by
        rw [h8k, show (256 : Nat) = 2 ^ 8 by decide, Nat.mul_div_mul_left _ _ (by decide)]
      have hd : (256 * x + y) / 2 ^ k = (256 * x) / 2 ^ k := by
        have hx0 : 256 * x = 2 ^ k * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by
          have hdm := (Nat.div_add_mod x (2 ^ (k - 8))).symm
          calc 256 * x = 2 ^ 8 * x := rfl
            _ = 2 ^ 8 * (2 ^ (k - 8) * (x / 2 ^ (k - 8)) + x % 2 ^ (k - 8)) := by rw [← hdm]
            _ = (2 ^ 8 * 2 ^ (k - 8)) * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by
                rw [Nat.mul_add, Nat.mul_assoc]
            _ = 2 ^ k * (x / 2 ^ (k - 8)) + 2 ^ 8 * (x % 2 ^ (k - 8)) := by rw [← h8k]
        have hsum : 2 ^ 8 * (x % 2 ^ (k - 8)) + y < 2 ^ k := by
          have hm : x % 2 ^ (k - 8) < 2 ^ (k - 8) := Nat.mod_lt _ (Nat.pow_pos (by decide))
          calc 2 ^ 8 * (x % 2 ^ (k - 8)) + y < 2 ^ 8 * (x % 2 ^ (k - 8)) + 2 ^ 8 := by omega
            _ = 2 ^ 8 * (x % 2 ^ (k - 8) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ 2 ^ 8 * 2 ^ (k - 8) := Nat.mul_le_mul_left _ hm
            _ = 2 ^ k := h8k.symm
        have hxy : 256 * x + y = (2 ^ 8 * (x % 2 ^ (k - 8)) + y) + (x / 2 ^ (k - 8)) * 2 ^ k := by
          rw [hx0, Nat.mul_comm (2 ^ k)]; omega
        rw [hxy, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hsum, Nat.zero_add, hdiv0]
      have h1' : (256 * x + y).testBit k = (256 * x).testBit k := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hd]
      rw [hyk, Bool.or_false, h1']

  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  dsimp only [addr] at hb0 hb1 hb2 hb3
  simp only [read32Mem,h1 1 (by omega),h1 2 (by omega),h1 3 (by omega),u32At,readLE,byteAt,addr,
    BitVec.append_eq,BitVec.toNat_append,UInt8.toNat]
  rw [show a+1+1 = a+2 from rfl, show a+2+1 = a+3 from rfl,
    show BitVec.ofNat 64 a = BitVec.ofNat 64 (a+0) from rfl,
    hor _ _ hb2,hor _ _ hb1,hor _ _ hb0]
  omega

theorem packOffset (x y z w : BitVec 8) :
    x.zeroExtend 64 ||| (y.zeroExtend 64 <<< (8:Nat)) ||| (z.zeroExtend 64 <<< (16:Nat)) |||
      (w.zeroExtend 64 <<< (24:Nat)) = (((w ++ z) ++ y) ++ x).zeroExtend 64 := by
  ext i hi
  simp only [BitVec.zeroExtend,BitVec.getElem_or,BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth,BitVec.getElem_append]
  have app {n : Nat} (a : BitVec n) (b : BitVec 8) (k : Nat) :
      (a ++ b).getLsbD k = if k < 8 then b.getLsbD k else a.getLsbD (k-8) :=
    BitVec.getLsbD_append
  rw [app ((w ++ z) ++ y) x i,app (w ++ z) y (i-8),app w z (i-8-8)]
  simp only [Nat.sub_sub,Nat.reduceAdd]
  by_cases a : i < 8
  · simp [a,show i < 16 by omega,show i < 24 by omega]
  by_cases b : i < 16
  · simp [a,b,show i < 24 by omega,show i-8 < 8 by omega,BitVec.getLsbD_of_ge x i (by omega)]
  by_cases c : i < 24
  · simp [a,b,c,show ¬i-8 < 8 by omega,show i-16 < 8 by omega,
      BitVec.getLsbD_of_ge x i (by omega),BitVec.getLsbD_of_ge y (i-8) (by omega)]
  simp [a,b,c,show ¬i-8 < 8 by omega,show ¬i-16 < 8 by omega,
    BitVec.getLsbD_of_ge x i (by omega),BitVec.getLsbD_of_ge y (i-8) (by omega),
    BitVec.getLsbD_of_ge z (i-16) (by omega)]

theorem offsetEq (m : Lantern.Reference.Memory) (a : Nat) (hf : Fits a 4) :
    (read32Mem m (addr a)).zeroExtend 64 = addr (offset m a) := by
  rw [offset_eq,← readOffsetNat m a hf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat]

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

def smallRead (e : Env) (i p n : Nat) : Event := ⟨pcAt e i,get e.cpu 2,[⟨false,addr p,n⟩],none⟩
theorem read4Step {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 31}
    (pos : At a.preset e m s i.val)
    (dst off : Nat) (imm : BitVec 12)
    (shown : atIns a.preset i.val = lwu (BitVec.ofNat 5 dst) 28 imm)
    (location : s.reg 28 + imm.signExtend 64 = addr (a.view+off))
    (fits : off+4 ≤ size ref a) (hal : off % 4 = 0)
    (allowed : ∀ j < 4, readable ref a (addr (a.view+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At a.preset e n (aluCpu s (BitVec.ofNat 5 dst) (addr (offset ref (a.view+off)))) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) (addr (offset ref (a.view+off))))
        [smallRead e i.val (a.view+off) 4] := by
  have win : RAMWindow (s.reg 28 + imm.signExtend 64) 4 := by
    rw [location, show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (by have := he.capacity;have := he.header;omega)
  have fit : Fits (a.view+off) 4 := by
    have := he.viewFits
    unfold Fits at *
    omega
  have halign : (s.reg 28 + imm.signExtend 64).toNat % 4 = 0 := by
    rw [location,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : a.view+off < 2^64)]
    have := he.viewAligned
    omega
  have perm : canReadSpan e.canRead (s.reg 28 + imm.signExtend 64) 4 = true := by
    rw [location]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (allowed j hj))
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    retire_load_4 m s pos.core.agrees pos.core.board 4 28 (BitVec.ofNat 5 dst) imm win halign perm
  let t := aluCpu s (BitVec.ofNat 5 dst) (addr (offset ref (a.view+off)))
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [shown]
    change aluCpu s _ ((read32Mem s.mem (s.reg 28 + imm.signExtend 64)).zeroExtend 64) = t
    rw [location]
    have memory : s.mem = ref := by
      funext q
      exact (pos.core.imageMemory q).trans (ha.2.1.memory q)
    rw [memory, offsetEq ref _ fit]
  have heval : (retireScalar 4 (atIns a.preset i.val)).run m = .ok true n := by rwa [shown]
  have hagrees : StateAgrees e.canRead n t := by rw [← sem, shown]; exact agrees
  have memorySame : t.mem = s.mem := by simp [t, aluCpu]
  have hkept : ∀ r, kept r → t.reg r = s.reg r := by
    intro r hr
    have ne : r ≠ BitVec.ofNat 5 dst := fun eq => dead (eq ▸ hr)
    exact getAluOther s r (BitVec.ofNat 5 dst) _ ne
  refine ⟨n, ⟨⟨board, hagrees, pos.core.sys.trans sys, memorySame.symm ▸ pos.core.placed,
    fun q => (congrFun memorySame q).trans (pos.core.imageMemory q),
    fun r hr => (hkept r hr).trans (pos.core.keptReg r hr)⟩, ?_⟩, ?_⟩
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · refine fragmentStep pos heval (by rw [shown]; rfl) sem.symm hagrees ?_
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [shown]
    change [DataAccess.mk false (s.reg 28 + imm.signExtend 64) 4] = _
    rw [location]

theorem read1Step {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 31}
    (pos : At a.preset e m s i.val)
    (dst off : Nat) (imm : BitVec 12)
    (shown : atIns a.preset i.val = lbu (BitVec.ofNat 5 dst) 28 imm)
    (location : s.reg 28 + imm.signExtend 64 = addr (a.view+off))
    (fits : off+1 ≤ size ref a) (hal : off % 1 = 0)
    (allowed : ∀ j < 1, readable ref a (addr (a.view+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At a.preset e n (aluCpu s (BitVec.ofNat 5 dst) ((ref (addr (a.view+off))).zeroExtend 64)) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) ((ref (addr (a.view+off))).zeroExtend 64))
        [smallRead e i.val (a.view+off) 1] := by
  have win : RAMWindow (s.reg 28 + imm.signExtend 64) 1 := by
    rw [location, show addr (a.view+off) = addr a.view + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.1.offset (by have := he.capacity;have := he.header;omega)
  have fit : Fits (a.view+off) 1 := by
    have := he.viewFits
    unfold Fits at *
    omega
  have halign : (s.reg 28 + imm.signExtend 64).toNat % 1 = 0 := by
    rw [location,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : a.view+off < 2^64)]
    have := he.viewAligned
    omega
  have perm : canReadSpan e.canRead (s.reg 28 + imm.signExtend 64) 1 = true := by
    rw [location]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (allowed j hj))
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    retire_load_1 m s pos.core.agrees pos.core.board 4 28 (BitVec.ofNat 5 dst) imm win halign perm
  let t := aluCpu s (BitVec.ofNat 5 dst) ((ref (addr (a.view+off))).zeroExtend 64)
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [shown]
    change aluCpu s _ ((s.mem (s.reg 28 + imm.signExtend 64)).zeroExtend 64) = t
    rw [location]
    have memory : s.mem = ref := by
      funext q
      exact (pos.core.imageMemory q).trans (ha.2.1.memory q)
    rw [memory]
  have heval : (retireScalar 4 (atIns a.preset i.val)).run m = .ok true n := by rwa [shown]
  have hagrees : StateAgrees e.canRead n t := by rw [← sem, shown]; exact agrees
  have memorySame : t.mem = s.mem := by simp [t, aluCpu]
  have hkept : ∀ r, kept r → t.reg r = s.reg r := by
    intro r hr
    have ne : r ≠ BitVec.ofNat 5 dst := fun eq => dead (eq ▸ hr)
    exact getAluOther s r (BitVec.ofNat 5 dst) _ ne
  refine ⟨n, ⟨⟨board, hagrees, pos.core.sys.trans sys, memorySame.symm ▸ pos.core.placed,
    fun q => (congrFun memorySame q).trans (pos.core.imageMemory q),
    fun r hr => (hkept r hr).trans (pos.core.keptReg r hr)⟩, ?_⟩, ?_⟩
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · refine fragmentStep pos heval (by rw [shown]; rfl) sem.symm hagrees ?_
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [shown]
    change [DataAccess.mk false (s.reg 28 + imm.signExtend 64) 1] = _
    rw [location]

def byteTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  [smallRead e 12 (a.view + (msgPos ref a + 8)) 1,
   smallRead e 13 (a.view + (msgPos ref a + 9)) 1,
   quietEvent e 14,
   quietEvent e 15,
   smallRead e 16 (a.view + (msgPos ref a + 10)) 1,
   quietEvent e 17,
   quietEvent e 18,
   smallRead e 19 (a.view + (msgPos ref a + 11)) 1,
   quietEvent e 20,
   quietEvent e 21]

theorem collectBytes (he : Entry ref a) (ha : admitted e ref a)
    (p12 : At a.preset e b s 12) (ptr : get s 28 = addr (a.view+msgPos ref a)) (enough : 12 ≤ rest ref a) :
    ∃ n t, At a.preset e n t 22 ∧ get t 5 = get s 5 ∧ get t 6 = get s 6 ∧ get t 7 = addr (inner ref a) ∧
      Fragment e b s n t (byteTrace e ref a) := by
  let s12 := s
  have fit : msgPos ref a + 12 ≤ size ref a := by
    have := he.capacity
    unfold rest at enough
    unfold msgPos
    omega
  let s13 := aluCpu s12 7 ((ref (addr (a.view+(msgPos ref a+8)))).zeroExtend 64)
  have loc12 : s12.reg 28 + (8 : BitVec 12).signExtend 64 = addr (a.view+(msgPos ref a+8)) := by
    change get s12 28 + addr 8 = _
    rw [show get s12 28 = addr (a.view+msgPos ref a) by simp (config := {decide := true}) only [s12,getAluOther,getAluSame,getBranch,wordZero,ptr]]
    rw [← Nat.add_assoc]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨b13,p13,w12⟩ := read1Step he ha (i := ⟨12,by decide⟩) p12 7 (msgPos ref a+8) 8
    rfl loc12 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p13 : At a.preset e b13 s13 13 := p13
  let s14 := aluCpu s13 31 ((ref (addr (a.view+(msgPos ref a+9)))).zeroExtend 64)
  have loc13 : s13.reg 28 + (9 : BitVec 12).signExtend 64 = addr (a.view+(msgPos ref a+9)) := by
    change get s13 28 + addr 9 = _
    rw [show get s13 28 = addr (a.view+msgPos ref a) by simp (config := {decide := true}) only [s13,s12,getAluOther,getAluSame,getBranch,wordZero,ptr]]
    rw [← Nat.add_assoc]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨b14,p14,w13⟩ := read1Step he ha (i := ⟨13,by decide⟩) p13 31 (msgPos ref a+9) 9
    rfl loc13 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p14 : At a.preset e b14 s14 14 := p14
  let s15 := aluCpu s14 31 (get s14 31 <<< (8:Nat))
  obtain ⟨b15,p15,w14⟩ := liftALU (i := ⟨14,by decide⟩) p14
    (retireSll _ _ p14.core.agrees p14.core.board 31 31 8) rfl rfl 31 _ (by decide)
    (show cpuStep s14 (atIns a.preset 14) = s15 from rfl)
  have p15 : At a.preset e b15 s15 15 := p15
  let s16 := aluCpu s15 7 (get s15 7 ||| get s15 31)
  obtain ⟨b16,p16,w15⟩ := liftALU (i := ⟨15,by decide⟩) p15
    (retireOr _ _ p15.core.agrees p15.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s15 (atIns a.preset 15) = s16 from rfl)
  have p16 : At a.preset e b16 s16 16 := p16
  let s17 := aluCpu s16 31 ((ref (addr (a.view+(msgPos ref a+10)))).zeroExtend 64)
  have loc16 : s16.reg 28 + (10 : BitVec 12).signExtend 64 = addr (a.view+(msgPos ref a+10)) := by
    change get s16 28 + addr 10 = _
    rw [show get s16 28 = addr (a.view+msgPos ref a) by simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getAluOther,getAluSame,getBranch,wordZero,ptr]]
    rw [← Nat.add_assoc]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨b17,p17,w16⟩ := read1Step he ha (i := ⟨16,by decide⟩) p16 31 (msgPos ref a+10) 10
    rfl loc16 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p17 : At a.preset e b17 s17 17 := p17
  let s18 := aluCpu s17 31 (get s17 31 <<< (16:Nat))
  obtain ⟨b18,p18,w17⟩ := liftALU (i := ⟨17,by decide⟩) p17
    (retireSll _ _ p17.core.agrees p17.core.board 31 31 16) rfl rfl 31 _ (by decide)
    (show cpuStep s17 (atIns a.preset 17) = s18 from rfl)
  have p18 : At a.preset e b18 s18 18 := p18
  let s19 := aluCpu s18 7 (get s18 7 ||| get s18 31)
  obtain ⟨b19,p19,w18⟩ := liftALU (i := ⟨18,by decide⟩) p18
    (retireOr _ _ p18.core.agrees p18.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s18 (atIns a.preset 18) = s19 from rfl)
  have p19 : At a.preset e b19 s19 19 := p19
  let s20 := aluCpu s19 31 ((ref (addr (a.view+(msgPos ref a+11)))).zeroExtend 64)
  have loc19 : s19.reg 28 + (11 : BitVec 12).signExtend 64 = addr (a.view+(msgPos ref a+11)) := by
    change get s19 28 + addr 11 = _
    rw [show get s19 28 = addr (a.view+msgPos ref a) by simp (config := {decide := true}) only [s19,s18,s17,s16,s15,s14,s13,s12,getAluOther,getAluSame,getBranch,wordZero,ptr]]
    rw [← Nat.add_assoc]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨b20,p20,w19⟩ := read1Step he ha (i := ⟨19,by decide⟩) p19 31 (msgPos ref a+11) 11
    rfl loc19 (by omega) (by omega) (fun _ hj => inView he (by omega) (by omega) hj) (by decide)
  have p20 : At a.preset e b20 s20 20 := p20
  let s21 := aluCpu s20 31 (get s20 31 <<< (24:Nat))
  obtain ⟨b21,p21,w20⟩ := liftALU (i := ⟨20,by decide⟩) p20
    (retireSll _ _ p20.core.agrees p20.core.board 31 31 24) rfl rfl 31 _ (by decide)
    (show cpuStep s20 (atIns a.preset 20) = s21 from rfl)
  have p21 : At a.preset e b21 s21 21 := p21
  let s22 := aluCpu s21 7 (get s21 7 ||| get s21 31)
  obtain ⟨b22,p22,w21⟩ := liftALU (i := ⟨21,by decide⟩) p21
    (retireOr _ _ p21.core.agrees p21.core.board 7 7 31) rfl rfl 7 _ (by decide)
    (show cpuStep s21 (atIns a.preset 21) = s22 from rfl)
  have p22 : At a.preset e b22 s22 22 := p22
  refine ⟨_,s22,p22,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,s12,getAluOther,getAluSame,getBranch,wordZero]
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,s12,getAluOther,getAluSame,getBranch,wordZero]
  · simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,s16,s15,s14,s13,getAluOther,getAluSame,getBranch,wordZero]
    rw [packOffset,inner,← offsetEq ref _ (innerFit he enough)]
    have eq (j : Nat) : addr (a.view+msgPos ref a+8) + addr j =
        addr (a.view+(msgPos ref a+(8+j))) := by
      rw [← show addr (a.view+msgPos ref a+8+j) = _ from BitVec.ofNat_add ..]
      simp only [Nat.add_assoc]
    unfold read32Mem
    rw [show (1#64) = addr 1 from rfl,show (2#64) = addr 2 from rfl,show (3#64) = addr 3 from rfl,
      eq 1,eq 2,eq 3,Nat.add_assoc a.view]
    rfl
  · exact fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 (fragmentAppend w15 (fragmentAppend w16 (fragmentAppend w17 (fragmentAppend w18 (fragmentAppend w19 (fragmentAppend w20 (w21)))))))))
theorem diff {x y : Nat} (hx : x < 2^64) (le : y ≤ x) :
    addr x - addr y = addr (x-y) := by
  have a : (addr x).toNat = x := Nat.mod_eq_of_lt hx
  have b : (addr y).toNat = y := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by change (addr y).toNat ≤ (addr x).toNat;omega),a,b,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]


def prefixTrace (e : Env) (ref : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 0 (a.view+16),
   readEvent e 1 (a.view+8),
   quietEvent e 2,
   quietEvent e 3] ++
  if 4 ≤ count ref a then
    [quietEvent e 4,
   smallRead e 5 (payload ref a) 4,
   quietEvent e 6] ++
    if message ref a ≤ count ref a then
      [quietEvent e 7,
   quietEvent e 8,
   quietEvent e 9] ++
      if 12 ≤ rest ref a then
        ([quietEvent e 10,
   quietEvent e 11] ++ byteTrace e ref a ++ [quietEvent e 22]) ++
        if inner ref a ≤ rest ref a then [quietEvent e 23,quietEvent e 24] else []
      else []
    else []
  else []

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, Fragment e e.sail e.cpu n t (prefixTrace e ref a) ∧
      ((Valid ref a ∧ At a.preset e n t 25 ∧ get t 6 = addr (position ref a) ∧ get t 5 = addr (length ref a)) ∨
       (¬ Valid ref a ∧ At a.preset e n t 29)) := by
  let s0 := e.cpu
  have p0 : At a.preset e e.sail s0 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  have ptr : get s0 10 = addr a.view := ha.2.1.argRegs 0 (by simp [argsList])
  let s1 := aluCpu s0 5 (addr (count ref a))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨0,by decide⟩) p0 (ptr)
    5 16 16 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p1 : At a.preset e b1 s1 1 := p1
  let s2 := aluCpu s1 6 (addr (start ref a))
  obtain ⟨b2,p2,w1⟩ := loadWord he ha (i := ⟨1,by decide⟩) p1 (by simp (config := {decide := true}) only [s1,getAluOther,getAluSame,getBranch,wordZero,ptr])
    6 8 8 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p2 : At a.preset e b2 s2 2 := p2
  let s3 := aluCpu s2 7 (4)
  obtain ⟨b3,p3,w2⟩ := liftALU (i := ⟨2,by decide⟩) p2
    (retireAddi _ _ p2.core.agrees p2.core.board 7 0 4) rfl rfl 7 _ (by decide)
    (show cpuStep s2 (atIns a.preset 2) = s3 from rfl)
  have p3 : At a.preset e b3 s3 3 := p3
  have x3 : (get s3 5).toNat = count ref a := by
    rw [show get s3 5 = addr (count ref a) by simp (config := {decide := true}) only [s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero]]
    exact Nat.mod_eq_of_lt (countLt ..)
  have y3 : (get s3 7).toNat = 4 := by
    rw [show get s3 7 = addr (4) by simp (config := {decide := true}) only [s3,getAluOther,getAluSame,getBranch,wordZero] <;> rfl]
    rfl
  by_cases h0 : 4 ≤ count ref a
  case neg =>
    let s29 := {s3 with pc := pcAt e 29}
    have take : ((get s3 5).toNat < (get s3 7).toNat) := by rw [x3,y3];exact Nat.lt_of_not_ge h0
    have sem : cpuStep s3 (atIns a.preset 3) = s29 := by
      change branchCpu s3 (p := (get s3 5).toNat < (get s3 7).toNat) 104 = _
      unfold branchCpu
      rw [ite_eq_left take,show (104 : BitVec 13).signExtend 64 = (104 : Addr) by decide,
        displace p3.pc 104 (by decide : addr (4*3)+104 = addr (4*29))]
    obtain ⟨b29,p29,w3⟩ := liftJump (i := ⟨3,by decide⟩) (j := 29) p3
      (retireBltu _ _ p3.core.agrees p3.core.board 5 7 104 (evenTarget (i := ⟨3,by decide⟩) p3 (by decide))) rfl rfl sem
    refine ⟨_,s29,?_,Or.inr ⟨fun h => h0 h.1,p29⟩⟩
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (w3)))
    simp only [prefixTrace,ite_eq_right h0,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at path ⊢
    exact path
  let s4 := {s3 with pc := pcAt e 4}
  have take : ¬((get s3 5).toNat < (get s3 7).toNat) := by rw [x3,y3];exact Nat.not_lt.mpr h0
  have sem : cpuStep s3 (atIns a.preset 3) = s4 := by
    change branchCpu s3 (p := (get s3 5).toNat < (get s3 7).toNat) 104 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p3.pc]
  obtain ⟨b4,p4,w3⟩ := liftJump (i := ⟨3,by decide⟩) (j := 4) p3
    (retireBltu _ _ p3.core.agrees p3.core.board 5 7 104 (evenTarget (i := ⟨3,by decide⟩) p3 (by decide))) rfl rfl sem
  let s5 := aluCpu s4 28 (get s4 10 + get s4 6)
  obtain ⟨b5,p5,w4⟩ := liftALU (i := ⟨4,by decide⟩) p4
    (retireAdd _ _ p4.core.agrees p4.core.board 28 10 6) rfl rfl 28 _ (by decide)
    (show cpuStep s4 (atIns a.preset 4) = s5 from rfl)
  have p5 : At a.preset e b5 s5 5 := p5
  let s6 := aluCpu s5 7 (addr (message ref a))
  have loc : s5.reg 28 + (0 : BitVec 12).signExtend 64 = addr (payload ref a) := by
    change get s5 28 + 0#64 = _
    rw [BitVec.add_zero]
    simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,ptr]
    simp only [addr,payload,BitVec.ofNat_add]
  obtain ⟨b6,p6,w5⟩ := read4Step he ha (i := ⟨5,by decide⟩) p5 7 (start ref a) 0 rfl loc
    (by have := he.capacity;omega) (by have := he.aligned;omega)
    (fun _ hj => readMessage he h0 hj) (by decide)
  have p6 : At a.preset e b6 s6 6 := p6
  have x6 : (get s6 5).toNat = count ref a := by
    rw [show get s6 5 = addr (count ref a) by simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero]]
    exact Nat.mod_eq_of_lt (countLt ..)
  have y6 : (get s6 7).toNat = message ref a := by
    rw [show get s6 7 = addr (message ref a) by simp (config := {decide := true}) only [s6,getAluOther,getAluSame,getBranch,wordZero]]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ref (payload ref a)) (by decide))
  by_cases h1 : message ref a ≤ count ref a
  case neg =>
    let s29 := {s6 with pc := pcAt e 29}
    have take : ((get s6 5).toNat < (get s6 7).toNat) := by rw [x6,y6];exact Nat.lt_of_not_ge h1
    have sem : cpuStep s6 (atIns a.preset 6) = s29 := by
      change branchCpu s6 (p := (get s6 5).toNat < (get s6 7).toNat) 92 = _
      unfold branchCpu
      rw [ite_eq_left take,show (92 : BitVec 13).signExtend 64 = (92 : Addr) by decide,
        displace p6.pc 92 (by decide : addr (4*6)+92 = addr (4*29))]
    obtain ⟨b29,p29,w6⟩ := liftJump (i := ⟨6,by decide⟩) (j := 29) p6
      (retireBltu _ _ p6.core.agrees p6.core.board 5 7 92 (evenTarget (i := ⟨6,by decide⟩) p6 (by decide))) rfl rfl sem
    refine ⟨_,s29,?_,Or.inr ⟨fun h => h1 h.2.1,p29⟩⟩
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (w6))))))
    simp only [prefixTrace,ite_eq_left h0,ite_eq_right h1,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at path ⊢
    exact path
  let s7 := {s6 with pc := pcAt e 7}
  have take : ¬((get s6 5).toNat < (get s6 7).toNat) := by rw [x6,y6];exact Nat.not_lt.mpr h1
  have sem : cpuStep s6 (atIns a.preset 6) = s7 := by
    change branchCpu s6 (p := (get s6 5).toNat < (get s6 7).toNat) 92 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p6.pc]
  obtain ⟨b7,p7,w6⟩ := liftJump (i := ⟨6,by decide⟩) (j := 7) p6
    (retireBltu _ _ p6.core.agrees p6.core.board 5 7 92 (evenTarget (i := ⟨6,by decide⟩) p6 (by decide))) rfl rfl sem
  let s8 := aluCpu s7 5 (get s7 5 - get s7 7)
  obtain ⟨b8,p8,w7⟩ := liftALU (i := ⟨7,by decide⟩) p7
    (retireSub _ _ p7.core.agrees p7.core.board 5 5 7) rfl rfl 5 _ (by decide)
    (show cpuStep s7 (atIns a.preset 7) = s8 from rfl)
  have p8 : At a.preset e b8 s8 8 := p8
  let s9 := aluCpu s8 28 (12)
  obtain ⟨b9,p9,w8⟩ := liftALU (i := ⟨8,by decide⟩) p8
    (retireAddi _ _ p8.core.agrees p8.core.board 28 0 12) rfl rfl 28 _ (by decide)
    (show cpuStep s8 (atIns a.preset 8) = s9 from rfl)
  have p9 : At a.preset e b9 s9 9 := p9
  have rest8 : get s8 5 = addr (rest ref a) := by
    simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero]
    exact diff (countLt ..) h1
  have x9 : (get s9 5).toNat = rest ref a := by
    rw [show get s9 5 = addr (rest ref a) by simp (config := {decide := true}) only [s9,getAluOther,getAluSame,getBranch,wordZero,rest8]]
    exact Nat.mod_eq_of_lt (restLt ..)
  have y9 : (get s9 28).toNat = 12 := by
    rw [show get s9 28 = addr (12) by simp (config := {decide := true}) only [s9,getAluOther,getAluSame,getBranch,wordZero] <;> rfl]
    rfl
  by_cases h2 : 12 ≤ rest ref a
  case neg =>
    let s29 := {s9 with pc := pcAt e 29}
    have take : ((get s9 5).toNat < (get s9 28).toNat) := by rw [x9,y9];exact Nat.lt_of_not_ge h2
    have sem : cpuStep s9 (atIns a.preset 9) = s29 := by
      change branchCpu s9 (p := (get s9 5).toNat < (get s9 28).toNat) 80 = _
      unfold branchCpu
      rw [ite_eq_left take,show (80 : BitVec 13).signExtend 64 = (80 : Addr) by decide,
        displace p9.pc 80 (by decide : addr (4*9)+80 = addr (4*29))]
    obtain ⟨b29,p29,w9⟩ := liftJump (i := ⟨9,by decide⟩) (j := 29) p9
      (retireBltu _ _ p9.core.agrees p9.core.board 5 28 80 (evenTarget (i := ⟨9,by decide⟩) p9 (by decide))) rfl rfl sem
    refine ⟨_,s29,?_,Or.inr ⟨fun h => h2 h.2.2.1,p29⟩⟩
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 (w9)))))))))
    simp only [prefixTrace,ite_eq_left h0,ite_eq_left h1,ite_eq_right h2,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at path ⊢
    exact path
  let s10 := {s9 with pc := pcAt e 10}
  have take : ¬((get s9 5).toNat < (get s9 28).toNat) := by rw [x9,y9];exact Nat.not_lt.mpr h2
  have sem : cpuStep s9 (atIns a.preset 9) = s10 := by
    change branchCpu s9 (p := (get s9 5).toNat < (get s9 28).toNat) 80 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p9.pc]
  obtain ⟨b10,p10,w9⟩ := liftJump (i := ⟨9,by decide⟩) (j := 10) p9
    (retireBltu _ _ p9.core.agrees p9.core.board 5 28 80 (evenTarget (i := ⟨9,by decide⟩) p9 (by decide))) rfl rfl sem
  let s11 := aluCpu s10 6 (get s10 6 + get s10 7)
  obtain ⟨b11,p11,w10⟩ := liftALU (i := ⟨10,by decide⟩) p10
    (retireAdd _ _ p10.core.agrees p10.core.board 6 6 7) rfl rfl 6 _ (by decide)
    (show cpuStep s10 (atIns a.preset 10) = s11 from rfl)
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 28 (get s11 10 + get s11 6)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireAdd _ _ p11.core.agrees p11.core.board 28 10 6) rfl rfl 28 _ (by decide)
    (show cpuStep s11 (atIns a.preset 11) = s12 from rfl)
  have p12 : At a.preset e b12 s12 12 := p12
  have msg11 : get s11 6 = addr (msgPos ref a) := by
    simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,getAluOther,getAluSame,getBranch,wordZero]
    simp only [addr,msgPos,BitVec.ofNat_add]
  have pos12 : get s12 28 = addr (a.view+msgPos ref a) := by
    simp (config := {decide := true}) only [s12,getAluOther,getAluSame,getBranch,wordZero,msg11]
    rw [show get s11 10 = addr a.view by simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,ptr]]
    exact (BitVec.ofNat_add ..).symm
  obtain ⟨b22,s22,p22,k5,k6,k7,bytesPath⟩ := collectBytes he ha p12 pos12 h2
  have x22 : (get s22 5).toNat = rest ref a := by
    rw [show get s22 5 = addr (rest ref a) by rw [k5];simp (config := {decide := true}) only [s12,s11,s10,s9,getAluOther,getAluSame,getBranch,wordZero,rest8]]
    exact Nat.mod_eq_of_lt (restLt ..)
  have y22 : (get s22 7).toNat = inner ref a := by
    rw [show get s22 7 = addr (inner ref a) by exact k7]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ref (a.view+msgPos ref a+8)) (by decide))
  by_cases h3 : inner ref a ≤ rest ref a
  case neg =>
    let s29 := {s22 with pc := pcAt e 29}
    have take : ((get s22 5).toNat < (get s22 7).toNat) := by rw [x22,y22];exact Nat.lt_of_not_ge h3
    have sem : cpuStep s22 (atIns a.preset 22) = s29 := by
      change branchCpu s22 (p := (get s22 5).toNat < (get s22 7).toNat) 28 = _
      unfold branchCpu
      rw [ite_eq_left take,show (28 : BitVec 13).signExtend 64 = (28 : Addr) by decide,
        displace p22.pc 28 (by decide : addr (4*22)+28 = addr (4*29))]
    obtain ⟨b29,p29,w22⟩ := liftJump (i := ⟨22,by decide⟩) (j := 29) p22
      (retireBltu _ _ p22.core.agrees p22.core.board 5 7 28 (evenTarget (i := ⟨22,by decide⟩) p22 (by decide))) rfl rfl sem
    refine ⟨_,s29,?_,Or.inr ⟨fun h => h3 h.2.2.2,p29⟩⟩
    have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 (fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend bytesPath (w22)))))))))))))
    simp only [prefixTrace,ite_eq_left h0,ite_eq_left h1,ite_eq_left h2,ite_eq_right h3,List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at path ⊢
    exact path
  let s23 := {s22 with pc := pcAt e 23}
  have take : ¬((get s22 5).toNat < (get s22 7).toNat) := by rw [x22,y22];exact Nat.not_lt.mpr h3
  have sem : cpuStep s22 (atIns a.preset 22) = s23 := by
    change branchCpu s22 (p := (get s22 5).toNat < (get s22 7).toNat) 28 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p22.pc]
  obtain ⟨b23,p23,w22⟩ := liftJump (i := ⟨22,by decide⟩) (j := 23) p22
    (retireBltu _ _ p22.core.agrees p22.core.board 5 7 28 (evenTarget (i := ⟨22,by decide⟩) p22 (by decide))) rfl rfl sem
  let s24 := aluCpu s23 6 (get s23 6 + get s23 7)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireAdd _ _ p23.core.agrees p23.core.board 6 6 7) rfl rfl 6 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from rfl)
  have p24 : At a.preset e b24 s24 24 := p24
  let s25 := aluCpu s24 5 (get s24 5 - get s24 7)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireSub _ _ p24.core.agrees p24.core.board 5 5 7) rfl rfl 5 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  refine ⟨_,s25,?_,Or.inl ⟨⟨h0,h1,h2,h3⟩,p25,?_,?_⟩⟩
  · have path := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (fragmentAppend w5 (fragmentAppend w6 (fragmentAppend w7 (fragmentAppend w8 (fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend bytesPath (fragmentAppend w22 (fragmentAppend w23 (w24)))))))))))))))
    simp only [prefixTrace,ite_eq_left h0,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,
      List.append_assoc,List.cons_append,List.nil_append] at path ⊢
    exact path
  · simp (config := {decide := true}) only [s25,s24,s23,getAluOther,getAluSame,getBranch,wordZero,k6,k7]
    rw [show get s12 6 = addr (msgPos ref a) by simp (config := {decide := true}) only [s12,getAluOther,getAluSame,getBranch,wordZero,msg11]]
    simp only [addr,position,BitVec.ofNat_add]
  · simp (config := {decide := true}) only [s25,s24,s23,getAluOther,getAluSame,getBranch,wordZero,k5,k7]
    rw [show get s12 5 = addr (rest ref a) by simp (config := {decide := true}) only [s12,s11,s10,s9,getAluOther,getAluSame,getBranch,wordZero,rest8]]
    exact diff (restLt ..) h3

end Lantern.Proofs.RISCV64.lantern_node_aggregate
