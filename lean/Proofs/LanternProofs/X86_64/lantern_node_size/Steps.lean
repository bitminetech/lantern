import LanternProofs.X86_64.lantern_node_size.Points

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem movMemStep (s : Cpu) (dst : GPR) (off : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.mem { base := some .rdi, disp := off }), len⟩ s =
      next (put s dst (s.mem.readSize .q (s.regs.get .rdi + off))) (addr len) := by
  rw [step_mov_reg_mem .q dst _ h rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem movRegStep (s : Cpu) (dst src : GPR) (h : Live s) :
    step (copy dst src) s = next (put s dst (s.regs.get src)) 3 := by
  rw [step_mov_reg_reg .q dst src h]
  simp [Value.writeView, getReg_q]

theorem movImmStep (s : Cpu) (r : GPR) (v : Val) (h : Live s) :
    step ⟨.mov .d (.reg r) (.imm v), 5⟩ s = next (put s r (Value.trunc .d v)) 5 := by
  rw [step_mov_reg_imm .d r v h]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

theorem mulSlotsStep (s : Cpu) (h : Live s) :
    step mulInst s =
      next { put (put s .rax (Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)).1)
                 .rdx (Value.mulPair .q (s.regs.get .rax) (s.regs.get .rcx)).2 with
        flags := Flags.mulFlags (Value.mulOverflow .q (s.regs.get .rax) (s.regs.get .rcx))
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 4 } } 3 := by
  simp [step, Cpu.stopped, h, Cpu.readOperand, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Oracle.draw, getReg_q, Value.writeView]

theorem addRegStep (s : Cpu) (dst src : GPR) (h : Live s) :
    step (binary .add dst src) s =
      next { put s dst (s.regs.get dst + s.regs.get src) with
        flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags } 3 := by
  rw [step_add_reg_reg .q dst src h]
  simp [getReg_q, Value.writeView, Flags.addResult]

theorem storeStep (s : Cpu) (h : Live s) :
    step store s = next
      { s with mem := s.mem.writeSize .q (s.regs.get .rsi) (s.regs.get .r8) } 3 := by
  rw [step_mov_mem_reg .q _ .r8 h rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

theorem successStep (s : Cpu) (h : Live s) :
    step success s =
      next { put s .rax 0 with
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 2 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Value.writeView, Value.trunc]

theorem returnStep (s : Cpu) (h : Live s)
    (hc : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step retInst s = { put s .rsp (s.regs.get .rsp + 8) with
      rip := s.mem.readSize .q (s.regs.get .rsp) } := by
  rw [step_ret_taken h (by simpa [Cpu.readMem] using hc)]
  rfl

theorem movQImmStep (s : Cpu) (dst : GPR) (v : Val) (len : Nat) (h : Live s) :
    step ⟨.mov .q (.reg dst) (.imm v), len⟩ s = next (put s dst v) (addr len) := by
  rw [step_mov_reg_imm .q dst v h]
  simp [Value.writeView, trunc_q]

theorem addImmStep (s : Cpu) (dst : GPR) (v : Val) (h : Live s) :
    step (imm .add dst v) s =
      next { put s dst (s.regs.get dst + v) with
        flags := Flags.add .q (s.regs.get dst) v s.flags } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, getReg_q, trunc_q,
    Value.writeView, Flags.addResult]

theorem maskStep (s : Cpu) (dst : GPR) (h : Live s) :
    step (imm .and dst (-8)) s =
      next { put s dst (s.regs.get dst &&& -8#64) with
        flags := Flags.logic .q (s.regs.get dst &&& -8#64)
          (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 4 := by
  simp [step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw,
    Value.writeView, getReg_q]

theorem shrStep (s : Cpu) (dst : GPR) (bits : BitVec 8) (k : Nat)
    (h : Live s) (hk : Flags.shiftCount .q bits = k) (hn : k ≠ 0) :
    step (shift .shr dst bits) s =
      next { put s dst (s.regs.get dst >>> k) with
        flags := Flags.shiftFlags .shr .q (s.regs.get dst) (s.regs.get dst >>> k) k
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4 := by
  rw [step_shift_reg_nonzero .shr .q dst bits h (hk.symm ▸ hn)]
  simp only [hk, getReg_q, trunc_q]
  rfl

theorem shlStep (s : Cpu) (dst : GPR) (bits : BitVec 8) (k : Nat)
    (h : Live s) (hk : Flags.shiftCount .q bits = k) (hn : k ≠ 0) :
    step (shift .shl dst bits) s =
      next { put s dst (s.regs.get dst <<< k) with
        flags := Flags.shiftFlags .shl .q (s.regs.get dst) (s.regs.get dst <<< k) k
          (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
          (s.oracle.bits (s.oracle.cursor + 2)) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4 := by
  rw [step_shift_reg_nonzero .shl .q dst bits h (hk.symm ▸ hn)]
  simp only [hk, getReg_q, trunc_q]
  rfl

theorem testStep (s : Cpu) (src : GPR) (h : Live s) :
    step (binary .test .rax src) s =
      next { s with
        flags := Flags.logic .q (s.regs.get .rax &&& s.regs.get src)
          (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } 3 := by
  rw [step_test_reg_reg .q .rax src h]
  simp [getReg_q, trunc_q]

theorem decrementAddress (s : Cpu) :
    decrementEA.offset s (s.rip + 4#64) = s.regs.get .rax - 1#64 := by
  change s.regs.get .rax + 0#64 + 0xffffffffffffffff#64 = _
  have equiv : 0xffffffffffffffff#64 = -1#64 := by decide
  calc
    _ = s.regs.get .rax + 0xffffffffffffffff#64 := congrArg (· + 0xffffffffffffffff#64) (BitVec.add_zero _)
    _ = s.regs.get .rax + -1#64 := congrArg (s.regs.get .rax + ·) equiv
    _ = _ := (BitVec.sub_eq_add_neg (s.regs.get .rax) 1#64).symm

theorem decrementStep (s : Cpu) (h : Live s) :
    step ⟨.lea .q .rcx decrementEA, 4⟩ s =
      { s with
        regs := s.regs.set .rcx (Value.writeView .q (s.regs.get .rcx)
          (decrementEA.offset s (s.rip + BitVec.ofNat 64 4)))
        rip := s.rip + BitVec.ofNat 64 4 } :=
  step_lea (len := 4) .q .rcx decrementEA h rfl

def assign {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (code : Instr) (dst : GPR) (value : Val)
    (hDst : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hin : instrAt off = some code) (hsize : off + code.len ≤ 508)
    (hstep : step code p.state = next (put p.state dst value) (addr code.len))
    {data : List DataAccess} (hdata : accessOf code p.state = data) :
    Point e (off + code.len) (tr ++ [(e.base + addr off, code)]) (acs ++ data) :=
  p.advance ha hin hsize hstep hdata (afterPC p code.len)
    (by obtain ⟨m, sp, l, d, i, o, f, r⟩ := framePut p.frame dst value hDst
        exact ⟨m, sp, l, d, i, o, f, r⟩)

def loadRoom {e : Env} {m : Memory} {a : Args} (ha : admitted e m a) (he : entry m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (dst : GPR) (field : Field) (len : Nat)
    (hDst : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hin : instrAt off = some (load dst field.offset len)) (hsize : off + len ≤ 508) :
    Point e (off + len) (tr ++ [(e.base + addr off, load dst field.offset len)])
      (acs ++ [⟨false, addr (a.room + field.offset), 8⟩]) := by
  let v := n (decodeRoom m a.room) field
  have hstep : step (load dst field.offset len) p.state =
      next (put p.state dst (addr v)) (addr len) := by
    rw [movMemStep _ _ _ _ p.frame.live, readWord e m a ha p.frame he _ (fieldFits field)]
    simp only [v, n, decodeField]
  have hdata : accessOf (load dst field.offset len) p.state =
      [DataAccess.mk false (addr (a.room + field.offset)) 8] := by
    have hptr : p.state.regs.get .rdi = addr a.room :=
      p.frame.input.trans (ha.2.argValues 0 (by simp [argsList]))
    change [DataAccess.mk false (p.state.regs.get .rdi + 0#64 + addr field.offset) 8] = _
    rw [hptr, BitVec.add_zero, ← BitVec.ofNat_add]
  let q := assign ha p (load dst field.offset len) dst (addr v) hDst hin hsize hstep hdata
  exact ⟨next (put p.state dst (addr v)) (addr len), q.walked, q.pc, q.frame⟩

def jumpToFailure {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (cc : Cc) (delta len : Nat) (taken : Bool)
    (hin : instrAt off = some ⟨.jcc cc (addr delta), len⟩) (hsize : off + len ≤ 508)
    (hpc : off + len + delta = failureOffset) (hflags : cc.eval p.state.flags = taken) :
    Point e (if taken then failureOffset else off + len)
      (tr ++ [(e.base + addr off, ⟨.jcc cc (addr delta), len⟩)]) acs := by
  let state := { p.state with rip := e.base + addr (if taken then failureOffset else off + len) }
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := by
    rw [← ha.1.loaded]
    exact ha.2.loaded
  have canon : canonical (e.base + addr failureOffset) = true :=
    bytesLoaded_canonical_at hload failureOffset (by decide)
  let q := p.advance ha hin hsize (out := state) (branchStep cc p.pc p.frame.live canon hpc _ hflags)
    (data := []) rfl rfl (by
      obtain ⟨m, sp, l, d, i, o, f, r⟩ := p.frame
      exact ⟨m, sp, l, d, i, o, f, r⟩)
  exact ⟨q.state, by simpa only [List.append_nil] using q.walked, q.pc, q.frame⟩

theorem carryAdd {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (prior : Flags) :
    (Flags.add .q (addr x) (addr y) prior).cf = decide (2 ^ 64 ≤ x + y) := by
  simp [Flags.add, Flags.addCF, Size.bits, uval_q, addr_exact hx, addr_exact hy]

theorem lowMul {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (Value.mulPair .q (addr x) (addr y)).1 = addr (x * y) := by
  rw [BitVec.toNat_eq]
  simp [Value.mulPair, uval_q, Size.bits, addr_exact hx, addr_exact hy, BitVec.toNat_ofNat]

theorem carryMul {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Value.mulOverflow .q (addr x) (addr y) = decide (2 ^ 64 ≤ x * y) := by
  change ((addr ((Value.uval .q (addr x) * Value.uval .q (addr y)) / 2 ^ 64) : Val) != 0) = _
  rw [uval_q, uval_q, addr_exact hx, addr_exact hy]
  have hdiv : x * y / 2 ^ 64 < 2 ^ 64 := by have := multiplyFits hx hy; omega
  by_cases h : 2 ^ 64 ≤ x * y
  · have hne : addr (x * y / 2 ^ 64) ≠ 0#64 :=
      fun he => by have := (addr_zero_iff hdiv).mp he; omega
    simp [h, hne]
  · have hz : addr (x * y / 2 ^ 64) = 0#64 := (addr_zero_iff hdiv).mpr (by omega)
    simp [h, hz]

end Lantern.Proofs.X86_64.lantern_node_size
