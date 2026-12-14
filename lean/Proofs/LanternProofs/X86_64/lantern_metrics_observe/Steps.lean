import LanternProofs.X86_64.lantern_metrics_observe.Execution

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

abbrev put (s : Cpu) (r : GPR) (v : Val) : Cpu := {s with regs := s.regs.set r v}
abbrev next (s : Cpu) (k : Val) : Cpu := {s with rip := s.rip + k}

theorem load (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (qmem src off), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get src + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem load32 (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .d (.reg dst) (qmem src off), len⟩ s =
      next (put s dst (Value.trunc .d (s.mem.readSize .d (s.regs.get src + off)))) (addr len) := by
  rw [step_mov_reg_mem .d dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem leaRip (s : Cpu) (dst : GPR) (d : Val) (h : Live s) :
    step ⟨.lea .q dst {ripRel := true, disp := d}, 7⟩ s =
      next (put s dst (s.rip + 7 + d)) 7 := by
  rw [step_lea .q dst _ h rfl]
  simp [Ea.offset, Value.writeView]

theorem shift4 (s : Cpu) (r : GPR) (h : Live s) :
    step ⟨.shift .shl .q (.reg r) (.imm8 4), 4⟩ s =
      next { put s r (s.regs.get r <<< 4) with
        flags := Flags.shiftFlags .shl .q (s.regs.get r) (s.regs.get r <<< 4) 4
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor + 3} } 4 := by
  rw [step_shift_reg_nonzero .shl .q r 4 h (by decide)]
  simp only [show Flags.shiftCount .q 4 = 4 from rfl, getReg_q, trunc_q]
  rfl

theorem addReg (s : Cpu) (r k : GPR) (h : Live s) :
    step ⟨.bin .add .q (.reg r) (.reg k), 3⟩ s =
      next { put s r (s.regs.get r + s.regs.get k) with
        flags := Flags.add .q (s.regs.get r) (s.regs.get k) s.flags } 3 := by
  rw [step_add_reg_reg .q r k h]
  simp [getReg_q, Value.writeView, Flags.addResult]

theorem incMem (s : Cpu) (ea : Ea) (k : Nat) (h : Live s) (hl : ea.lock = false) :
    step ⟨.un .inc .q (.mem ea), k⟩ s =
      let p := ea.addr s (s.rip + addr k)
      let v := s.mem.readSize .q p
      next {s with
        mem := s.mem.writeSize .q p (v + 1),
        flags := Flags.inc .q v s.flags} (addr k) := by
  cases hseg : ea.seg with
  | none =>
    simp [step, Cpu.stopped, h, Op.lockIllegal, hl, hseg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setFlags, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Flags.addResult, trunc_q, Ea.addr, Ea.offset]
  | some seg =>
    cases seg <;> simp [step, Cpu.stopped, h, Op.lockIllegal, hl, hseg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setFlags, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Flags.addResult, trunc_q, Ea.addr, Ea.offset, Cpu.segBase]

theorem addMem (s : Cpu) (h : Live s) :
    step addSum s =
      let p := s.regs.get .rdi + 8
      let v := s.mem.readSize .q p
      let w := s.regs.get .rdx
      next {s with
        mem := s.mem.writeSize .q p (v + w),
        flags := Flags.add .q v w s.flags} 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setRip, Cpu.readMem, Cpu.writeMem, Cpu.setFlags, Ea.addr,
    Ea.offset, getReg_q, Flags.addResult, trunc_q]

theorem zeroStep (s : Cpu) (h : Live s) :
    step zeroIndex s =
      next { put s .rax 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := {s.oracle with cursor := s.oracle.cursor + 1} } 2 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Oracle.draw, Value.writeView, Value.trunc]

theorem cmpCountStep (s : Cpu) (h : Live s) :
    step cmpCount s = next {s with flags := Flags.sub .q (s.regs.get .rax) (s.regs.get .rcx) s.flags} 3 := by
  rw [step_cmp_reg_reg .q .rax .rcx h]
  simp [getReg_q]

theorem cmpEdgeStep (s : Cpu) (h : Live s) :
    step cmpEdge s =
      next {s with
        flags := Flags.sub .q (s.regs.get .rdx) (s.mem.readSize .q (s.regs.get .r8)) s.flags} 3 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, getReg_q]

theorem compareAboveEqual (x y : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  by_cases h : y.toNat ≤ x.toNat
  · have h' : ¬x.toNat < y.toNat := by omega
    simp [Cc.eval, Flags.sub, Flags.subCF, uval_q, h, h']
  · have h' : x.toNat < y.toNat := by omega
    simp [Cc.eval, Flags.sub, Flags.subCF, uval_q, h, h']

theorem compareBelowEqual (x y : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  have hz : (x - y = 0) ↔ x = y := by
    constructor <;> intro h <;> bv_omega
  change (decide (Value.uval .q x < Value.uval .q y) ||
    Value.isZero .q (Flags.subResult .q x y)) = _
  unfold Flags.subResult Value.isZero
  rw [trunc_q, trunc_q, uval_q, uval_q]
  by_cases he : x = y
  · subst y
    simp
  · have hn : x.toNat ≠ y.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
    have hh : (x - y == 0) = false := beq_eq_false_iff_ne.mpr (fun h => he (hz.mp h))
    rw [hh, Bool.or_false]
    by_cases hlt : x.toNat < y.toNat
    · have hle : x.toNat ≤ y.toNat := by omega
      simp [hlt, hle]
    · have hle : ¬x.toNat ≤ y.toNat := by omega
      simp [hlt, hle]

theorem nextEdgeStep (s : Cpu) (h : Live s) :
    step nextEdge s =
      next { put s .r8 (s.regs.get .r8 + 16) with
        flags := Flags.add .q (s.regs.get .r8) 16 s.flags } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.setFlags, getReg_q, Value.writeView,
    Flags.addResult, trunc_q]

theorem incIndexStep (s : Cpu) (h : Live s) :
    step incIndex s =
      next {put s .rax (s.regs.get .rax + 1) with flags := Flags.inc .q (s.regs.get .rax) s.flags} 3 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Cpu.setFlags, getReg_q, Value.writeView, Flags.addResult, trunc_q]

theorem retStep (s : Cpu) (h : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step returnInst s =
      {put s .rsp (s.regs.get .rsp + 8) with rip := s.mem.readSize .q (s.regs.get .rsp)} := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hc)]
  rfl

theorem unshift (x : Val) (k : Nat) : x <<< k = x * addr (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq, Nat.mul_mod]

theorem addr_exact {n : Nat} (hn : n < 2 ^ 64) : (addr n).toNat = n :=
  Nat.mod_eq_of_lt hn

theorem readWord (m : Mem) (p : Nat) (hf : Fits p 8) :
    m.readSize .q (addr p) = (decode m.read p).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [readSize_q_u64At _ _ _ (fun _ => rfl) hf, ← decode_nat]
  rfl

theorem writeWord (m : Mem) (p : Nat) (v : UInt64) (hf : Fits p 8) :
    WordWrite m.read (m.writeSize .q (addr p) v.toBitVec).read p v := by
  constructor
  · unfold u64At Mem.writeSize
    rw [show Size.q.bytes = 8 from rfl, readLE_write8 _ _ _ hf]
    rfl
  · exact writeSize_q_unchanged _ _ _ hf

theorem read32 (m : Mem) (p n : Nat) (hf : Fits p 4) (hr : u32At m.read p = n) :
    Value.trunc .d (m.readSize .d (addr p)) = addr n := by
  have h : (m.readSize .d (addr p)).toNat = u32At m.read p :=
    readN_toNat_eq_readLE _ _ _ 4 (fun _ => rfl) hf (by decide)
  have hn : n < 2 ^ 32 := by
    rw [← hr]
    exact readLE_lt m.read p 4
  have eq := BitVec.eq_of_toNat_eq (by rw [h, hr, addr_exact (by omega)] :
    (m.readSize .d (addr p)).toNat = (addr n).toNat)
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  unfold Value.trunc
  rw [BitVec.toNat_and, addr_exact (by omega : n < 2 ^ 64)]
  change n &&& (2 ^ 32 - 1) = n
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

end Lantern.Proofs.X86_64.lantern_metrics_observe
