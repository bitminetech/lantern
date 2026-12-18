import LanternProofs.RISCV64.lantern_node_body_item.Loop

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_body_item

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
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
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 115}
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
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 115}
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
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 115}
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

theorem diff {x y : Nat} (hx : x < 2^64) (le : y ≤ x) :
    addr x - addr y = addr (x-y) := by
  have a : (addr x).toNat = x := Nat.mod_eq_of_lt hx
  have b : (addr y).toNat = y := Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by change (addr y).toNat ≤ (addr x).toNat;omega),a,b,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]


theorem loadQuery {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 115}
    (pos : At a.preset e m s i.val) (view : get s 11 = addr a.query) (dst off : Nat) (imm : BitVec 12)
    (shown : atIns a.preset i.val = queryWord (BitVec.ofNat 5 dst) imm)
    (encoded : imm.signExtend 64 = addr off)
    (fits : off+8 ≤ 16) (hal : off % 8 = 0)
    (allowed : ∀ j < 8, readable ref a (addr (a.query+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At a.preset e n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.query+off)))) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.query+off))))
        [readEvent e i.val (a.query+off)] := by
  have location : s.reg 11 + imm.signExtend 64 = addr (a.query+off) := by
    rw [encoded, show s.reg 11 = get s 11 from rfl, view]
    exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 11 + imm.signExtend 64) 8 := by
    rw [location, show addr (a.query+off) = addr a.query + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.2.2.offset fits
  have fit : Fits (a.query+off) 8 := by have := he.queryFits;unfold Fits at *;omega
  have perm : canReadSpan e.canRead (s.reg 11 + imm.signExtend 64) 8 = true := by
    rw [location]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (allowed j hj))
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    retire_load_8 m s pos.core.agrees pos.core.board 4 11 _ imm win
      (location.symm ▸ alignedWord _ _ fit he.queryAligned hal) perm
  let t := aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.query+off)))
  have sem : cpuStep s (atIns a.preset i.val) = t := by
    rw [shown]
    change aluCpu s _ (read64Mem s.mem (s.reg 11 + imm.signExtend 64)) = t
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
    change [DataAccess.mk false (s.reg 11 + imm.signExtend 64) 8] = _
    rw [location]

end Lantern.Proofs.RISCV64.lantern_node_body_item
